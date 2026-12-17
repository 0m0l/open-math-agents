import OMAReductions.R_mo_107534_R3

/-!
# Proof of mo-107534.R3.H3

We prove `OMA.R_mo_107534_R3.H3`: for all `n >= 4` and `7/2 <= x < 4*(n+2)` with
`(n+1)^2 < 128*(x+1)^3`, the second derivative numerator of `log(powerSum (n+1) x / powerSum n x)`
is nonnegative.
-/

open Finset Set Filter MeasureTheory intervalIntegral
open scoped Real Topology

namespace Mo107534H3

/-! ## Section 1: Improper exponential-polynomial integrals -/

lemma hasDerivAt_poly_exp (m : ℕ) (B : ℝ) (hB : 0 < B) (v : ℝ) :
    HasDerivAt (fun t : ℝ =>
        -(Real.exp (-B * t) * ∑ j ∈ range (m + 1),
          ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * t ^ j / B ^ (m + 1 - j)))
      (v ^ m * Real.exp (-B * v)) v := by
  have hB0 : B ≠ 0 := hB.ne'
  have hsum : HasDerivAt (fun t : ℝ => ∑ j ∈ range (m + 1),
        ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * t ^ j / B ^ (m + 1 - j))
      (∑ j ∈ range (m + 1),
        ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * ((j : ℝ) * v ^ (j - 1)) / B ^ (m + 1 - j)) v := by
    apply HasDerivAt.fun_sum
    intro j _
    have hp := (hasDerivAt_pow j v).const_mul ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ))
    exact (hp.div_const (B ^ (m + 1 - j))).congr_deriv (by ring)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-B * t)) (-B * Real.exp (-B * v)) v := by
    have h1 := ((hasDerivAt_id v).const_mul (-B)).exp
    exact h1.congr_deriv (by simp [mul_comm])
  have hprod := (hexp.mul hsum).neg
  refine hprod.congr_deriv ?_
  have htel : B * (∑ j ∈ range (m + 1),
        ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * v ^ j / B ^ (m + 1 - j)) -
      (∑ j ∈ range (m + 1),
        ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * ((j : ℝ) * v ^ (j - 1)) / B ^ (m + 1 - j)) =
      v ^ m := by
    let term : ℕ → ℝ := fun j =>
      ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * v ^ j / B ^ (m - j)
    have h1 : B * (∑ j ∈ range (m + 1),
        ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * v ^ j / B ^ (m + 1 - j)) =
        ∑ j ∈ range (m + 1), term j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      dsimp only [term]
      rw [hsub, pow_succ]
      field_simp [hB0]
    have h2 : (∑ j ∈ range (m + 1),
        ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * ((j : ℝ) * v ^ (j - 1)) / B ^ (m + 1 - j)) =
        ∑ j ∈ range m, term j := by
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero]
      apply sum_congr rfl
      intro j hj
      have hjm : j < m := mem_range.mp hj
      have hsub : m + 1 - (j + 1) = m - j := by omega
      have hfac : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hfac0 : (Nat.factorial j : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      have hj10 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [term]
      rw [hsub, Nat.add_sub_cancel, hfac]
      field_simp [hfac0, hj10, hB0]
    rw [h1, h2, sum_range_succ]
    have hlast : term m = v ^ m := by
      dsimp only [term]
      have hfm0 : (Nat.factorial m : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      simp [hfm0]
    linarith
  calc
    -(-B * Real.exp (-B * v) *
        ∑ j ∈ range (m + 1), ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * v ^ j / B ^ (m + 1 - j) +
      Real.exp (-B * v) *
        ∑ j ∈ range (m + 1), ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * ((j : ℝ) * v ^ (j - 1)) / B ^ (m + 1 - j))
      = Real.exp (-B * v) * (B * (∑ j ∈ range (m + 1),
          ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * v ^ j / B ^ (m + 1 - j)) -
        (∑ j ∈ range (m + 1),
          ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * ((j : ℝ) * v ^ (j - 1)) / B ^ (m + 1 - j))) := by ring
    _ = Real.exp (-B * v) * v ^ m := by rw [htel]
    _ = v ^ m * Real.exp (-B * v) := by ring

lemma tendsto_pow_mul_exp_neg_atTop (j : ℕ) (B : ℝ) (hB : 0 < B) :
    Tendsto (fun t : ℝ => t ^ j * Real.exp (-B * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => u ^ j * Real.exp (-u)) atTop (𝓝 0) := by
    simpa [Real.exp_neg, div_eq_mul_inv] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j)
  have h2 : Tendsto (fun t : ℝ => B * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hB tendsto_id
  have h3 := (h1.comp h2).div_const (B ^ j)
  rw [zero_div] at h3
  refine h3.congr fun t => ?_
  dsimp only [Function.comp_apply]
  have hB0 : B ^ j ≠ 0 := pow_ne_zero j hB.ne'
  rw [mul_pow, show -(B * t) = -B * t by ring]
  field_simp [hB0]

lemma tendsto_poly_exp_primitive (m : ℕ) (B : ℝ) (hB : 0 < B) :
    Tendsto (fun t : ℝ =>
        -(Real.exp (-B * t) * ∑ j ∈ range (m + 1),
          ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) * t ^ j / B ^ (m + 1 - j)))
      atTop (𝓝 0) := by
  have hsum : Tendsto (fun t : ℝ => ∑ j ∈ range (m + 1),
      ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) / B ^ (m + 1 - j) *
        (t ^ j * Real.exp (-B * t))) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _j ∈ range (m + 1), (0 : ℝ) := by simp
    rw [h0]
    exact tendsto_finsetSum _ fun j _ => by
      simpa using (tendsto_pow_mul_exp_neg_atTop j B hB).const_mul
        (((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) / B ^ (m + 1 - j))
  have hneg : Tendsto (fun t : ℝ => -(∑ j ∈ range (m + 1),
      ((Nat.factorial m : ℝ) / (Nat.factorial j : ℝ)) / B ^ (m + 1 - j) *
        (t ^ j * Real.exp (-B * t)))) atTop (𝓝 0) := by
    simpa using hsum.neg
  refine hneg.congr fun t => ?_
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

lemma integrableOn_pow_mul_exp_neg_Ioi (m : ℕ) (B : ℝ) (hB : 0 < B) :
    IntegrableOn (fun v : ℝ => v ^ m * Real.exp (-B * v)) (Ioi 0) volume :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun _ _ => hasDerivAt_poly_exp m B hB _)
    (fun _ ht => mul_nonneg (pow_nonneg ht.le m) (Real.exp_nonneg _))
    (tendsto_poly_exp_primitive m B hB)

lemma integral_Ioi_pow_mul_exp_neg (m : ℕ) (B : ℝ) (hB : 0 < B) :
    (∫ v in Ioi (0 : ℝ), v ^ m * Real.exp (-B * v)) = (Nat.factorial m : ℝ) / B ^ (m + 1) := by
  have hint := integrableOn_pow_mul_exp_neg_Ioi m B hB
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun _ _ => hasDerivAt_poly_exp m B hB _) hint (tendsto_poly_exp_primitive m B hB)
  rw [h, zero_sub, neg_neg, mul_zero, Real.exp_zero, one_mul, sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, Nat.sub_zero,
    zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div, sum_const_zero, zero_add]

/-! ## Section 2: 2nd-order Euler-Maclaurin and Fourier series of B_2 -/

lemma local_error_B2 (a b : ℝ) (hab : a ≤ b) (f0 f1 f2 : ℝ → ℝ)
    (hc0 : ContinuousOn f0 (Icc a b)) (hc1 : ContinuousOn f1 (Icc a b))
    (hd01 : ∀ t ∈ Set.Ioo a b, HasDerivAt f0 (f1 t) t)
    (hd12 : ∀ t ∈ Set.Ioo a b, HasDerivAt f1 (f2 t) t)
    (hi2 : IntervalIntegrable f2 volume a b) :
    trapezoidal_error f0 1 a b = (b - a) ^ 2 / 12 * (f1 b - f1 a) -
      (1 / 2 : ℝ) * (∫ t in a..b, ((t - a) ^ 2 - (b - a) * (t - a) + (b - a) ^ 2 / 6) * f2 t) := by
  let h := b - a
  let P2 : ℝ → ℝ := fun t => (t - a) ^ 2 - h * (t - a) + h ^ 2 / 6
  let P1 : ℝ → ℝ := fun t => 2 * (t - a) - h
  have hP2d : ∀ t : ℝ, HasDerivAt P2 (P1 t) t := by
    intro t
    have ht := (hasDerivAt_id t).sub_const a
    exact (((ht.pow 2).sub (ht.const_mul h)).add_const (h ^ 2 / 6)).congr_deriv
      (by dsimp only [P1, Pi.pow_apply, id_eq]; ring)
  have hP1d : ∀ t : ℝ, HasDerivAt P1 2 t := by
    intro t
    have ht := (hasDerivAt_id t).sub_const a
    exact ((ht.const_mul 2).sub_const h).congr_deriv (by ring)
  have hP2c : Continuous P2 := by dsimp only [P2]; fun_prop
  have hP1c : Continuous P1 := by dsimp only [P1]; fun_prop
  have hi1 : IntervalIntegrable f1 volume a b := hc1.intervalIntegrable_of_Icc hab
  have e1 := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := P2) (u' := P1) (v := f1) (v' := f2)
    hP2c.continuousOn (by simpa only [Set.uIcc_of_le hab] using hc1)
    (fun t _ => hP2d t) (by simpa only [min_eq_left hab, max_eq_right hab] using hd12)
    (hP1c.intervalIntegrable a b) hi2
  have e2 := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := P1) (u' := fun _ => (2 : ℝ)) (v := f0) (v' := f1)
    hP1c.continuousOn (by simpa only [Set.uIcc_of_le hab] using hc0)
    (fun t _ => hP1d t) (by simpa only [min_eq_left hab, max_eq_right hab] using hd01)
    intervalIntegrable_const hi1
  have hP2a : P2 a = h ^ 2 / 6 := by dsimp only [P2]; ring
  have hP2b : P2 b = h ^ 2 / 6 := by dsimp only [P2, h]; ring
  have hP1a : P1 a = -h := by dsimp only [P1]; ring
  have hP1b : P1 b = h := by dsimp only [P1, h]; ring
  rw [hP2a, hP2b] at e1
  rw [hP1a, hP1b, intervalIntegral.integral_const_mul] at e2
  dsimp only [trapezoidal_error]
  rw [trapezoidal_integral_one]
  dsimp only [h] at e1 e2 ⊢
  linear_combination (e1 - e2) / 2

lemma composite_error_B2 (M : ℕ) (hM : 0 < M) (f0 f1 f2 : ℝ → ℝ)
    (hc0 : ContinuousOn f0 (Icc 0 1)) (hc1 : ContinuousOn f1 (Icc 0 1))
    (hd01 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f0 (f1 t) t)
    (hd12 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f1 (f2 t) t)
    (hi2 : IntervalIntegrable f2 volume 0 1) :
    trapezoidal_error f0 M 0 1 = (f1 1 - f1 0) / (12 * (M : ℝ) ^ 2) -
      (1 / (2 * (M : ℝ) ^ 2)) *
        (∫ t in (0 : ℝ)..1, bernoulliFun 2 (Int.fract ((M : ℝ) * t)) * f2 t) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  let a : ℕ → ℝ := fun i => (i : ℝ) / M
  have ha : ∀ i ≤ M, a i ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨by dsimp only [a]; positivity, (div_le_one hM0).mpr (by exact_mod_cast hi)⟩
  have hstep : ∀ i : ℕ, a (i + 1) - a i = 1 / (M : ℝ) := fun i => by
    dsimp only [a]; push_cast; ring
  have ham : ∀ i : ℕ, a i ≤ a (i + 1) := fun i => by
    rw [← sub_nonneg, hstep]; positivity
  have hBc : Continuous (fun t : ℝ => bernoulliFun 2 (Int.fract ((M : ℝ) * t))) := by
    have h1 : Continuous (fun u : ℝ => u ^ 2 - u + 6⁻¹) := by fun_prop
    have h2 : Continuous (fun u : ℝ => (Int.fract u) ^ 2 - Int.fract u + 6⁻¹) :=
      h1.continuousOn.comp_fract'' (by norm_num)
    have h3 : (fun t : ℝ => bernoulliFun 2 (Int.fract ((M : ℝ) * t))) =
        (fun u : ℝ => (Int.fract u) ^ 2 - Int.fract u + 6⁻¹) ∘ (fun t : ℝ => (M : ℝ) * t) := by
      funext t; simp [bernoulliFun_two]
    rw [h3]
    exact h2.comp (continuous_const.mul continuous_id)
  let K : ℝ → ℝ := fun t => (bernoulliFun 2 (Int.fract ((M : ℝ) * t)) / (M : ℝ) ^ 2) * f2 t
  have hKi : IntervalIntegrable K volume 0 1 := by
    have hKc : Continuous (fun t : ℝ => bernoulliFun 2 (Int.fract ((M : ℝ) * t)) / (M : ℝ) ^ 2) :=
      hBc.div_const _
    exact hi2.continuousOn_mul hKc.continuousOn
  have hint : ∀ (g : ℝ → ℝ), IntervalIntegrable g volume 0 1 → ∀ i < M,
      IntervalIntegrable g volume (a i) (a (i + 1)) := by
    intro g hg i hi
    apply hg.mono _ le_rfl
    rw [Set.uIcc_of_le (ham i), Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc (ha i hi.le).1 (ha (i + 1) (by omega)).2
  have he : ∀ i ∈ range M,
      trapezoidal_error f0 1 (a i) (a (i + 1)) =
      (1 / (M : ℝ)) ^ 2 / 12 * (f1 (a (i + 1)) - f1 (a i)) -
        (1 / 2 : ℝ) * (∫ t in a i..a (i + 1), K t) := by
    intro i hi
    have hi' := mem_range.mp hi
    have hs : Icc (a i) (a (i + 1)) ⊆ Icc 0 1 :=
      Icc_subset_Icc (ha i hi'.le).1 (ha (i + 1) (by omega)).2
    have hso : Set.Ioo (a i) (a (i + 1)) ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht =>
      ⟨lt_of_le_of_lt (ha i hi'.le).1 ht.1, lt_of_lt_of_le ht.2 (ha (i + 1) (by omega)).2⟩
    have hh := local_error_B2 (a i) (a (i + 1)) (ham i) f0 f1 f2
      (hc0.mono hs) (hc1.mono hs)
      (fun t ht => hd01 t (hso ht)) (fun t ht => hd12 t (hso ht)) (hint f2 hi2 i hi')
    have heq : (∫ t in a i..a (i + 1),
        ((t - a i) ^ 2 - (a (i + 1) - a i) * (t - a i) + (a (i + 1) - a i) ^ 2 / 6) * f2 t) =
        ∫ t in a i..a (i + 1), K t := by
      apply intervalIntegral.integral_congr_ae
      have hne : ∀ᵐ t ∂volume, t ≠ a (i + 1) := by
        rw [ae_iff]; simp
      filter_upwards [hne] with t htne htmem
      have ht' : t ∈ Icc (a i) (a (i + 1)) := by
        simpa only [Set.uIcc_of_le (ham i)] using Set.uIoc_subset_uIcc htmem
      have htlt : t < a (i + 1) := lt_of_le_of_ne ht'.2 htne
      have hlo : (i : ℝ) ≤ (M : ℝ) * t := by
        simpa [a, mul_comm] using (div_le_iff₀ hM0).mp ht'.1
      have hhi : (M : ℝ) * t < (i : ℝ) + 1 := by
        have h1 : (M : ℝ) * t < ((i + 1 : ℕ) : ℝ) := by
          simpa [a, mul_comm] using (lt_div_iff₀ hM0).mp htlt
        push_cast at h1; exact h1
      have hfr : Int.fract ((M : ℝ) * t) = (M : ℝ) * t - i := by
        rw [← Int.fract_sub_intCast ((M : ℝ) * t) (i : ℤ)]
        simpa only [Int.cast_natCast] using Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      dsimp only [K]
      rw [bernoulliFun_two, hfr, hstep i]
      dsimp only [a]
      congr 1
      field_simp [hM0.ne']
    rw [heq, hstep i] at hh
    exact hh
  have hsum := Finset.sum_congr rfl he
  have hleft : (∑ i ∈ range M, trapezoidal_error f0 1 (a i) (a (i + 1))) =
      trapezoidal_error f0 M 0 1 := by
    have hh := sum_trapezoidal_error_adjacent_intervals (f := f0) (a := 0) (h := 1 / (M : ℝ)) hM
      (by simpa [ne_of_gt hM0] using
        (hc0.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1) : IntervalIntegrable f0 volume 0 1))
    simpa [a, div_eq_mul_inv, Nat.cast_add, Nat.cast_one, ne_of_gt hM0] using hh
  have htel := TrapezoidFourth.telescope (fun i => f1 (a i)) M
  have haM : a M = 1 := div_self hM0.ne'
  have ha0 : a 0 = 0 := by simp [a]
  rw [haM, ha0] at htel
  have hright : (∑ i ∈ range M, ∫ t in a i..a (i + 1), K t) = ∫ t in (0 : ℝ)..1, K t := by
    rw [sum_integral_adjacent_intervals (fun i hi => hint K hKi i hi), haM, ha0]
  rw [hleft, sum_sub_distrib, ← mul_sum, ← mul_sum, htel, hright] at hsum
  have hKeq : (∫ t in (0 : ℝ)..1, K t) =
      (1 / (M : ℝ) ^ 2) * ∫ t in (0 : ℝ)..1, bernoulliFun 2 (Int.fract ((M : ℝ) * t)) * f2 t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [K]
    ring
  rw [hsum, hKeq]
  field_simp [hM0.ne']

lemma hasSum_bernoulliFun_two_cos (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    HasSum (fun r : ℕ =>
        (1 / (π ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2)) * Real.cos (2 * π * ((r + 1 : ℕ) : ℝ) * u))
      (bernoulliFun 2 u) := by
  have h1 := hasSum_one_div_nat_pow_mul_cos (k := 1) (by decide) hu
  have hval : ((-1 : ℝ) ^ (1 + 1) * (2 * π) ^ (2 * 1) / 2 / (Nat.factorial (2 * 1) : ℝ) *
      (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval u) =
      π ^ 2 * bernoulliFun 2 u := by
    have hB : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval u =
        bernoulliFun 2 u := rfl
    rw [hB]
    have hf : (Nat.factorial (2 * 1) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hf]
    ring
  rw [hval] at h1
  have h2 := h1.div_const (π ^ 2)
  have hpi0 : (π : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  rw [mul_div_cancel_left₀ _ hpi0] at h2
  have h3 := (hasSum_nat_add_iff' 1).mpr h2
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 * 1 ≠ 0),
    div_zero, zero_mul, zero_div, sub_zero] at h3
  refine h3.congr_fun fun r => ?_
  have hpi0' : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hr0 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [show 2 * 1 = 2 by rfl]
  field_simp [hpi0', hr0]

lemma cos_two_pi_mul_fract (k : ℕ) (y : ℝ) :
    Real.cos (2 * π * (k : ℝ) * Int.fract y) = Real.cos (2 * π * (k : ℝ) * y) := by
  have h : 2 * π * (k : ℝ) * y =
      2 * π * (k : ℝ) * Int.fract y + ((k : ℤ) * ⌊y⌋ : ℤ) * (2 * π) := by
    rw [Int.fract]
    push_cast
    ring
  rw [h, Real.cos_add_int_mul_two_pi]

lemma ibp_cos_second_deriv (ω : ℝ) (hω : Real.sin ω = 0) (hωc : Real.cos ω = 1)
    (f0 f1 f2 : ℝ → ℝ)
    (hc0 : ContinuousOn f0 (Icc 0 1)) (hc1 : ContinuousOn f1 (Icc 0 1))
    (hd01 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f0 (f1 t) t)
    (hd12 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f1 (f2 t) t)
    (hi2 : IntervalIntegrable f2 volume 0 1) :
    (∫ t in (0 : ℝ)..1, Real.cos (ω * t) * f2 t) =
      (f1 1 - f1 0) - ω ^ 2 * (∫ t in (0 : ℝ)..1, Real.cos (ω * t) * f0 t) := by
  have hi1 : IntervalIntegrable f1 volume 0 1 := hc1.intervalIntegrable_of_Icc (by norm_num)
  have hcos_d : ∀ t : ℝ, HasDerivAt (fun s => Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
    intro t
    have h := (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
    exact h.congr_deriv (by simp; ring)
  have hsin_d : ∀ t : ℝ, HasDerivAt (fun s => Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
    intro t
    have h := (Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
    exact h.congr_deriv (by simp; ring)
  have hcos_c : Continuous (fun s : ℝ => Real.cos (ω * s)) := by fun_prop
  have hsin_c : Continuous (fun s : ℝ => Real.sin (ω * s)) := by fun_prop
  have e1 := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun s => Real.cos (ω * s)) (u' := fun s => -ω * Real.sin (ω * s)) (v := f1) (v' := f2)
    hcos_c.continuousOn (by simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hc1)
    (fun t _ => hcos_d t)
    (by simpa only [min_eq_left (by norm_num : (0 : ℝ) ≤ 1), max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] using hd12)
    ((continuous_const.mul hsin_c).intervalIntegrable 0 1) hi2
  have e2 := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun s => Real.sin (ω * s)) (u' := fun s => ω * Real.cos (ω * s)) (v := f0) (v' := f1)
    hsin_c.continuousOn (by simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hc0)
    (fun t _ => hsin_d t)
    (by simpa only [min_eq_left (by norm_num : (0 : ℝ) ≤ 1), max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] using hd01)
    ((continuous_const.mul hcos_c).intervalIntegrable 0 1) hi1
  simp only [mul_one, mul_zero, Real.cos_zero, Real.sin_zero, hωc, hω, one_mul, zero_mul, sub_zero] at e1 e2
  have hneg : (∫ t in (0 : ℝ)..1, (-ω * Real.sin (ω * t)) * f1 t) =
      -ω * (∫ t in (0 : ℝ)..1, Real.sin (ω * t) * f1 t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _; ring
  have hpos : (∫ t in (0 : ℝ)..1, (ω * Real.cos (ω * t)) * f0 t) =
      ω * (∫ t in (0 : ℝ)..1, Real.cos (ω * t) * f0 t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _; ring
  rw [hneg] at e1
  rw [hpos] at e2
  linear_combination e1 + ω * e2

lemma poisson_trapezoidal_error (M : ℕ) (hM : 0 < M) (f0 f1 f2 : ℝ → ℝ)
    (hc0 : ContinuousOn f0 (Icc 0 1)) (hc1 : ContinuousOn f1 (Icc 0 1))
    (hd01 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f0 (f1 t) t)
    (hd12 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f1 (f2 t) t)
    (hi2 : IntervalIntegrable f2 volume 0 1) :
    trapezoidal_error f0 M 0 1 =
      2 * ∑' r : ℕ, ∫ t in (0 : ℝ)..1, f0 t * Real.cos (2 * π * ((r + 1 : ℕ) : ℝ) * (M : ℝ) * t) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hEM := composite_error_B2 M hM f0 f1 f2 hc0 hc1 hd01 hd12 hi2
  let g : ℕ → ℝ → ℝ := fun r t =>
    (1 / (π ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2)) *
      Real.cos (2 * π * ((r + 1 : ℕ) : ℝ) * (M : ℝ) * t) * f2 t
  have hpw : ∀ t : ℝ, bernoulliFun 2 (Int.fract ((M : ℝ) * t)) * f2 t = ∑' r : ℕ, g r t := by
    intro t
    have hfr : Int.fract ((M : ℝ) * t) ∈ Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hs := (hasSum_bernoulliFun_two_cos _ hfr).mul_right (f2 t)
    rw [← hs.tsum_eq]
    congr 1; funext r
    dsimp only [g]
    rw [cos_two_pi_mul_fract (r + 1) ((M : ℝ) * t)]
    ring_nf
  have hI2 : IntegrableOn f2 (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hi2
  have hg_int : ∀ r : ℕ, Integrable (g r) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    intro r
    have hc : Continuous (fun t : ℝ => (1 / (π ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2)) *
        Real.cos (2 * π * ((r + 1 : ℕ) : ℝ) * (M : ℝ) * t)) := by fun_prop
    have hi : IntervalIntegrable (g r) volume 0 1 := hi2.continuousOn_mul hc.continuousOn
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hi
  have hg_sum : Summable (fun r : ℕ => ∫ t in Ioc (0 : ℝ) 1, ‖g r t‖) := by
    have hbase : Summable (fun r : ℕ => ((1 / π ^ 2) * ∫ t in Ioc (0 : ℝ) 1, ‖f2 t‖) *
        (1 / ((r + 1 : ℕ) : ℝ) ^ 2)) := by
      have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
      exact ((hs.comp_injective Nat.succ_injective).mul_left _)
    refine Summable.of_nonneg_of_le
      (fun r => setIntegral_nonneg measurableSet_Ioc (fun t _ => norm_nonneg _)) ?_ hbase
    intro r
    have hbound : ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖g r t‖ ≤ ((1 / π ^ 2) * (1 / ((r + 1 : ℕ) : ℝ) ^ 2)) * ‖f2 t‖ := by
      intro t _
      dsimp only [g]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 1 / (π ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2))]
      calc
        1 / (π ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2) *
            |Real.cos (2 * π * ((r + 1 : ℕ) : ℝ) * (M : ℝ) * t)| * |f2 t|
          ≤ 1 / (π ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2) * 1 * |f2 t| := by
            gcongr; exact Real.abs_cos_le_one _
        _ = ((1 / π ^ 2) * (1 / ((r + 1 : ℕ) : ℝ) ^ 2)) * |f2 t| := by ring
    calc
      ∫ t in Ioc (0 : ℝ) 1, ‖g r t‖
        ≤ ∫ t in Ioc (0 : ℝ) 1, ((1 / π ^ 2) * (1 / ((r + 1 : ℕ) : ℝ) ^ 2)) * ‖f2 t‖ :=
          setIntegral_mono_on (hg_int r).norm (hI2.norm.const_mul _) measurableSet_Ioc hbound
      _ = ((1 / π ^ 2) * (1 / ((r + 1 : ℕ) : ℝ) ^ 2)) * ∫ t in Ioc (0 : ℝ) 1, ‖f2 t‖ :=
          integral_const_mul _ _
      _ = ((1 / π ^ 2) * ∫ t in Ioc (0 : ℝ) 1, ‖f2 t‖) * (1 / ((r + 1 : ℕ) : ℝ) ^ 2) := by ring
  have hswap : (∫ t in (0 : ℝ)..1, bernoulliFun 2 (Int.fract ((M : ℝ) * t)) * f2 t) =
      ∑' r : ℕ, ∫ t in (0 : ℝ)..1, g r t := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have h1 : (∫ t in Ioc (0 : ℝ) 1, bernoulliFun 2 (Int.fract ((M : ℝ) * t)) * f2 t) =
        ∫ t in Ioc (0 : ℝ) 1, ∑' r : ℕ, g r t := by
      congr 1; funext t; exact hpw t
    rw [h1]
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm hg_int hg_sum).symm
  let A : ℕ → ℝ := fun r => (f1 1 - f1 0) / (π ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2)
  let B : ℕ → ℝ := fun r =>
    -4 * (M : ℝ) ^ 2 * (∫ t in (0 : ℝ)..1, f0 t * Real.cos (2 * π * ((r + 1 : ℕ) : ℝ) * (M : ℝ) * t))
  have hterm : ∀ r : ℕ, (∫ t in (0 : ℝ)..1, g r t) = A r + B r := by
    intro r
    let ω : ℝ := 2 * π * ((r + 1 : ℕ) : ℝ) * (M : ℝ)
    have hω_eq : ω = 0 + ((((r + 1) * M : ℕ) : ℤ) : ℝ) * (2 * π) := by
      dsimp only [ω]; push_cast; ring
    have hsin : Real.sin ω = 0 := by
      rw [hω_eq, Real.sin_add_int_mul_two_pi, Real.sin_zero]
    have hcos : Real.cos ω = 1 := by
      rw [hω_eq, Real.cos_add_int_mul_two_pi, Real.cos_zero]
    have hibp := ibp_cos_second_deriv ω hsin hcos f0 f1 f2 hc0 hc1 hd01 hd12 hi2
    have hgl : (∫ t in (0 : ℝ)..1, g r t) =
        (1 / (π ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2)) * (∫ t in (0 : ℝ)..1, Real.cos (ω * t) * f2 t) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _; dsimp only [g, ω]; ring
    have hcomm : (∫ t in (0 : ℝ)..1, Real.cos (ω * t) * f0 t) =
        ∫ t in (0 : ℝ)..1, f0 t * Real.cos (2 * π * ((r + 1 : ℕ) : ℝ) * (M : ℝ) * t) := by
      apply intervalIntegral.integral_congr
      intro t _; dsimp only [ω]; ring
    rw [hgl, hibp, hcomm]
    dsimp only [A, B, ω]
    have hpi0 : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have hr0 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpi0, hr0]
    ring
  have hA_hasSum : HasSum A ((f1 1 - f1 0) / 6) := by
    have hz := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
      div_zero, sub_zero] at hz
    have h1 := hz.mul_left ((f1 1 - f1 0) / π ^ 2)
    have hval : (f1 1 - f1 0) / π ^ 2 * (π ^ 2 / 6) = (f1 1 - f1 0) / 6 := by
      have hpi0 : (π : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
      field_simp [hpi0]
    rw [hval] at h1
    refine h1.congr_fun fun r => ?_
    dsimp only [A]; ring
  have hsum_g : Summable (fun r : ℕ => ∫ t in (0 : ℝ)..1, g r t) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hg_sum
    intro r
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact norm_integral_le_integral_norm _
  have hB_sum : Summable B := by
    have heq : B = fun r => (∫ t in (0 : ℝ)..1, g r t) - A r := by
      funext r; linarith [hterm r]
    rw [heq]
    exact hsum_g.sub hA_hasSum.summable
  have htsum_split : (∑' r : ℕ, ∫ t in (0 : ℝ)..1, g r t) = (f1 1 - f1 0) / 6 + ∑' r : ℕ, B r := by
    have h1 : (fun r => ∫ t in (0 : ℝ)..1, g r t) = fun r => A r + B r := funext hterm
    rw [h1, hA_hasSum.summable.tsum_add hB_sum, hA_hasSum.tsum_eq]
  rw [hEM, hswap, htsum_split]
  have hB_pull : (∑' r : ℕ, B r) =
      (-4 * (M : ℝ) ^ 2) * ∑' r : ℕ,
        ∫ t in (0 : ℝ)..1, f0 t * Real.cos (2 * π * ((r + 1 : ℕ) : ℝ) * (M : ℝ) * t) := by
    dsimp only [B]
    exact tsum_mul_left
  rw [hB_pull]
  field_simp [hM0.ne']
  ring

/-! ## Section 3: Complex rectangle shift and Abel-Plana identity -/

lemma mem_slitPlane_of_nonneg_of_ne_zero {z : ℂ} (hre : 0 ≤ z.re) (hne : z ≠ 0) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : 0 < z.re
  · exact Or.inl h
  · right
    have hre0 : z.re = 0 := le_antisymm (not_lt.mp h) hre
    intro him0
    exact hne (Complex.ext hre0 him0)

lemma norm_clog_le_abs_log_add_pi (z : ℂ) :
    ‖Complex.log z‖ ≤ |Real.log ‖z‖| + π := by
  have h := Complex.log_re z
  have hi := Complex.log_im z
  calc
    ‖Complex.log z‖ ≤ |(Complex.log z).re| + |(Complex.log z).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |Real.log ‖z‖| + |Complex.arg z| := by rw [h, hi]
    _ ≤ |Real.log ‖z‖| + π := by gcongr; exact Complex.abs_arg_le_pi z

lemma differentiableAt_cpow_const_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) (c : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => w ^ c) z := by
  have h := (Complex.hasStrictFDerivAt_cpow' (x := z) (y := c) hz).differentiableAt
  have hpair : DifferentiableAt ℂ (fun w : ℂ => (w, c)) z :=
    differentiableAt_id.prodMk (differentiableAt_const c)
  exact h.comp z hpair

lemma continuousOn_fc_f0 (x : ℝ) (hx : 4 ≤ x) (R : ℝ) :
    ContinuousOn (fun z : ℂ => z ^ (x : ℂ)) (uIcc (0 : ℝ) 1 ×ℂ uIcc 0 R) := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    rw [ContinuousWithinAt, Complex.zero_cpow (by exact_mod_cast (show x ≠ 0 by linarith))]
    have h1 : Tendsto (fun w : ℂ => ‖w‖ ^ x) (𝓝 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ x)).continuousAt
        (x := (0 : ℝ))
      rw [ContinuousAt, Real.zero_rpow (by linarith)] at hc
      exact hc.comp (continuous_norm.tendsto 0 |>.trans (by simp))
    have h2 : Tendsto (fun w : ℂ => ‖w ^ (x : ℂ)‖) (𝓝 0) (𝓝 0) := by
      refine h1.congr fun w => ?_
      simp [Complex.norm_cpow_real]
    exact (tendsto_zero_iff_norm_tendsto_zero.mpr h2).mono_left nhdsWithin_le_nhds
  · have hre : 0 ≤ z.re := by
      have h := hz.1; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h; exact h.1
    have hslit := mem_slitPlane_of_nonneg_of_ne_zero hre hz0
    exact (differentiableAt_cpow_const_slitPlane hslit (x : ℂ)).continuousAt.continuousWithinAt

lemma continuousOn_fc_f2 (x : ℝ) (hx : 4 ≤ x) (R : ℝ) :
    ContinuousOn (fun z : ℂ => z ^ (x : ℂ) * (Complex.log z) ^ 2)
      (uIcc (0 : ℝ) 1 ×ℂ uIcc 0 R) := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    rw [ContinuousWithinAt, Complex.zero_cpow (by exact_mod_cast (show x ≠ 0 by linarith)), zero_mul]
    have h1 : Tendsto (fun t : ℝ => t ^ x * (2 * Real.log t ^ 2 + 2 * π ^ 2)) (𝓝[≥] 0) (𝓝 0) := by
      have hc := PowerSumRealEndpoint.continuousOn_log_polynomial x 2 0 (2 * π ^ 2) (by linarith)
      have hc0 := hc 0 (by simp)
      rw [ContinuousWithinAt] at hc0
      simp only [Real.zero_rpow (by linarith : x ≠ 0), zero_mul] at hc0
      refine hc0.congr fun t => ?_
      ring
    have h2 : Tendsto (fun w : ℂ => ‖w‖ ^ x * (2 * Real.log ‖w‖ ^ 2 + 2 * π ^ 2)) (𝓝 0) (𝓝 0) := by
      have hnorm : Tendsto (fun w : ℂ => ‖w‖) (𝓝 (0 : ℂ)) (𝓝[≥] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using continuous_norm.tendsto (0 : ℂ))
          (Filter.Eventually.of_forall fun w => norm_nonneg w)
      exact h1.comp hnorm
    refine (tendsto_zero_iff_norm_tendsto_zero.mpr ?_).mono_left nhdsWithin_le_nhds
    refine squeeze_zero (fun w => norm_nonneg _) (fun w => ?_) h2
    by_cases hw : w = 0
    · subst hw; simp [Real.zero_rpow (by linarith : x ≠ 0)]
    · rw [norm_mul, norm_pow, Complex.norm_cpow_real]
      have hlog := norm_clog_le_abs_log_add_pi w
      have hsq : ‖Complex.log w‖ ^ 2 ≤ 2 * Real.log ‖w‖ ^ 2 + 2 * π ^ 2 := by
        have h3 := pow_le_pow_left₀ (norm_nonneg _) hlog 2
        have h4 : (|Real.log ‖w‖| + π) ^ 2 ≤ 2 * |Real.log ‖w‖| ^ 2 + 2 * π ^ 2 := by
          nlinarith [sq_nonneg (|Real.log ‖w‖| - π)]
        rw [sq_abs] at h4
        exact h3.trans h4
      exact mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (norm_nonneg w) x)
  · have hre : 0 ≤ z.re := by
      have h := hz.1; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h; exact h.1
    have hslit := mem_slitPlane_of_nonneg_of_ne_zero hre hz0
    have hc1 := (differentiableAt_cpow_const_slitPlane hslit (x : ℂ)).continuousAt
    have hc2 := (Complex.hasDerivAt_log hslit).continuousAt.pow 2
    exact (hc1.mul hc2).continuousWithinAt

lemma contour_cos_eq_Ioi (Fc : ℂ → ℂ) (F : ℝ → ℝ) (ω : ℝ) (hω : 0 < ω)
    (hω_sin : Real.sin ω = 0) (hω_cos : Real.cos ω = 1)
    (hF_real : ∀ t ∈ Icc (0 : ℝ) 1, Fc (t : ℂ) = (F t : ℂ))
    (hFc_cont : ∀ R : ℝ, 0 ≤ R → ContinuousOn Fc (uIcc (0 : ℝ) 1 ×ℂ uIcc 0 R))
    (hFc_diff : ∀ R : ℝ, 0 < R → DifferentiableOn ℂ Fc (Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioo 0 R))
    (hFc_growth : ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im →
      ‖Fc z‖ ≤ C * (1 + ‖z‖ ^ K))
    (hright_int : IntegrableOn (fun v : ℝ => (Fc (1 + v * Complex.I)).im * Real.exp (-ω * v)) (Ioi 0) volume)
    (hleft_int : IntegrableOn (fun v : ℝ => (Fc (v * Complex.I)).im * Real.exp (-ω * v)) (Ioi 0) volume) :
    (∫ t in (0 : ℝ)..1, F t * Real.cos (ω * t)) =
      ∫ v in Ioi (0 : ℝ), (Fc (1 + v * Complex.I) - Fc (v * Complex.I)).im * Real.exp (-ω * v) := by
  let g : ℂ → ℂ := fun z => Fc z * Complex.exp (Complex.I * (ω : ℂ) * z)
  have hexp_ω : Complex.exp (Complex.I * (ω : ℂ)) = 1 := by
    rw [mul_comm Complex.I (ω : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hω_cos, hω_sin]
    simp
  have hrect : ∀ R : ℝ, 0 < R →
      (∫ t in (0 : ℝ)..1, F t * Real.cos (ω * t)) -
      (∫ t in (0 : ℝ)..1, (g ((t : ℂ) + (R : ℂ) * Complex.I)).re) -
      (∫ v in (0 : ℝ)..R, (Fc (1 + (v : ℂ) * Complex.I)).im * Real.exp (-ω * v)) +
      (∫ v in (0 : ℝ)..R, (Fc ((v : ℂ) * Complex.I)).im * Real.exp (-ω * v)) = 0 := by
    intro R hR
    have hgc : ContinuousOn g (uIcc (0 : ℝ) 1 ×ℂ uIcc 0 R) :=
      (hFc_cont R hR.le).mul (Complex.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn
    have hgd : DifferentiableOn ℂ g (Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioo 0 R) :=
      (hFc_diff R hR).mul (Differentiable.differentiableOn
        (Complex.differentiable_exp.comp (differentiable_id.const_mul _)))
    have hcg := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      g 0 ((1 : ℂ) + (R : ℂ) * Complex.I)
      (by simpa [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im] using hgc)
      (by simpa [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
            min_eq_left (by norm_num : (0 : ℝ) ≤ 1), max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
            min_eq_left hR.le, max_eq_right hR.le] using hgd)
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_zero, Complex.ofReal_one,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, sub_zero, smul_eq_mul] at hcg
    have hre0 := congr_arg Complex.re hcg
    simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at hre0
    have hint_bot : IntervalIntegrable (fun t : ℝ => g (t : ℂ)) volume 0 1 := by
      refine (hgc.comp (Complex.continuous_ofReal.continuousOn) fun t ht => ?_).intervalIntegrable_of_Icc (by norm_num)
      refine ⟨by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht,
              by simp [hR.le]⟩
    have hint_top : IntervalIntegrable (fun t : ℝ => g ((t : ℂ) + (R : ℂ) * Complex.I)) volume 0 1 := by
      refine (hgc.comp ((Complex.continuous_ofReal.add continuous_const).continuousOn) fun t ht => ?_).intervalIntegrable_of_Icc (by norm_num)
      refine ⟨by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht,
              by simp [hR.le]⟩
    have hint_right : IntervalIntegrable (fun v : ℝ => g (1 + (v : ℂ) * Complex.I)) volume 0 R := by
      refine (hgc.comp ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn) fun v hv => ?_).intervalIntegrable_of_Icc hR.le
      refine ⟨by simp, by simpa [Set.uIcc_of_le hR.le] using hv⟩
    have hint_left : IntervalIntegrable (fun v : ℝ => g ((v : ℂ) * Complex.I)) volume 0 R := by
      refine (hgc.comp ((Complex.continuous_ofReal.mul continuous_const).continuousOn) fun v hv => ?_).intervalIntegrable_of_Icc hR.le
      refine ⟨by simp, by simpa [Set.uIcc_of_le hR.le] using hv⟩
    have hbot_eq : (∫ t in (0 : ℝ)..1, g (t : ℂ)).re = ∫ t in (0 : ℝ)..1, F t * Real.cos (ω * t) := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_bot]
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
      dsimp only [Function.comp_apply, Complex.reCLM_apply, g]
      rw [hF_real t ht']
      have he : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos (ω * t), ← Complex.ofReal_sin (ω * t)]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
    have htop_eq : (∫ t in (0 : ℝ)..1, g ((t : ℂ) + (R : ℂ) * Complex.I)).re =
        ∫ t in (0 : ℝ)..1, (g ((t : ℂ) + (R : ℂ) * Complex.I)).re := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_top]
      rfl
    have hright_eq : (∫ v in (0 : ℝ)..R, g (1 + (v : ℂ) * Complex.I)).im =
        ∫ v in (0 : ℝ)..R, (Fc (1 + (v : ℂ) * Complex.I)).im * Real.exp (-ω * v) := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint_right]
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only [Function.comp_apply, Complex.imCLM_apply, g]
      have he : Complex.exp (Complex.I * (ω : ℂ) * (1 + (v : ℂ) * Complex.I)) =
          ((Real.exp (-ω * v) : ℝ) : ℂ) := by
        have h1 : Complex.I * (ω : ℂ) * (1 + (v : ℂ) * Complex.I) =
            Complex.I * (ω : ℂ) + ((-ω * v : ℝ) : ℂ) := by
          push_cast; linear_combination (ω : ℂ) * (v : ℂ) * Complex.I_sq
        rw [h1, Complex.exp_add, hexp_ω, one_mul, Complex.ofReal_exp]
      rw [he, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hleft_eq : (∫ v in (0 : ℝ)..R, g ((v : ℂ) * Complex.I)).im =
        ∫ v in (0 : ℝ)..R, (Fc ((v : ℂ) * Complex.I)).im * Real.exp (-ω * v) := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint_left]
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only [Function.comp_apply, Complex.imCLM_apply, g]
      have he : Complex.exp (Complex.I * (ω : ℂ) * ((v : ℂ) * Complex.I)) =
          ((Real.exp (-ω * v) : ℝ) : ℂ) := by
        have h1 : Complex.I * (ω : ℂ) * ((v : ℂ) * Complex.I) = ((-ω * v : ℝ) : ℂ) := by
          push_cast; linear_combination (ω : ℂ) * (v : ℂ) * Complex.I_sq
        rw [h1, Complex.ofReal_exp]
      rw [he, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hbot_eq, htop_eq, hright_eq, hleft_eq] at hre0
    linarith
  obtain ⟨C, hC0, K, hgrowth⟩ := hFc_growth
  have htop_lim : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..1, (g ((t : ℂ) + (R : ℂ) * Complex.I)).re)
      atTop (𝓝 0) := by
    have hbound_lim : Tendsto (fun R : ℝ => C * (1 + (1 + R) ^ K) * Real.exp (-ω * R)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => (1 + R) ^ K * Real.exp (-ω * R)) atTop (𝓝 0) := by
        have hshift := (tendsto_pow_mul_exp_neg_atTop K ω hω).comp
          (Filter.tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
        have h2 := hshift.const_mul (Real.exp ω)
        rw [mul_zero] at h2
        refine h2.congr fun R => ?_
        dsimp only [Function.comp_apply, id_eq]
        rw [← mul_assoc, mul_comm (Real.exp ω), mul_assoc, ← Real.exp_add]
        congr 2; ring
      have h2 : Tendsto (fun R : ℝ => Real.exp (-ω * R)) atTop (𝓝 0) := by
        simpa using tendsto_pow_mul_exp_neg_atTop 0 ω hω
      simpa using ((h2.add h1).const_mul C).congr fun R => by ring
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound_lim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
    have hR0 : 0 ≤ R := by linarith
    rw [Real.norm_eq_abs]
    have habs : |∫ t in (0 : ℝ)..1, (g ((t : ℂ) + (R : ℂ) * Complex.I)).re| ≤
        ∫ t in (0 : ℝ)..1, C * (1 + (1 + R) ^ K) * Real.exp (-ω * R) := by
      refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
      have hgc : ContinuousOn (fun t : ℝ => (g ((t : ℂ) + (R : ℂ) * Complex.I)).re) (Icc 0 1) := by
        have h1 : ContinuousOn g (uIcc (0 : ℝ) 1 ×ℂ uIcc 0 R) :=
          (hFc_cont R hR0).mul (Complex.continuous_exp.comp
            (continuous_const.mul continuous_id)).continuousOn
        exact Complex.continuous_re.comp_continuousOn
          (h1.comp ((Complex.continuous_ofReal.add continuous_const).continuousOn) fun t ht =>
            ⟨by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht,
             by simp [hR0]⟩)
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hgc.intervalIntegrable_of_Icc (by norm_num)).abs intervalIntegrable_const ?_
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      let z : ℂ := (t : ℂ) + (R : ℂ) * Complex.I
      have hzn : ‖z‖ ≤ 1 + R := by
        calc
          ‖z‖ ≤ ‖(t : ℂ)‖ + ‖(R : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |t| + |R| := by simp
          _ = t + R := by rw [abs_of_nonneg ht0, abs_of_nonneg hR0]
          _ ≤ 1 + R := by linarith
      have hexp_n : ‖Complex.exp (Complex.I * (ω : ℂ) * z)‖ = Real.exp (-ω * R) := by
        rw [Complex.norm_exp]
        congr 1
        dsimp only [z]
        simp [Complex.mul_re, Complex.mul_im]
      calc
        |(g z).re| ≤ ‖g z‖ := Complex.abs_re_le_norm _
        _ = ‖Fc z‖ * Real.exp (-ω * R) := by dsimp only [g]; rw [norm_mul, hexp_n]
        _ ≤ C * (1 + ‖z‖ ^ K) * Real.exp (-ω * R) := by
            gcongr
            exact hgrowth z (by simp [z, ht0]) (by simp [z, hR0])
        _ ≤ C * (1 + (1 + R) ^ K) * Real.exp (-ω * R) := by
            gcongr
    simpa [intervalIntegral.integral_const] using habs
  have hright_lim := intervalIntegral_tendsto_integral_Ioi 0 hright_int tendsto_id
  have hleft_lim := intervalIntegral_tendsto_integral_Ioi 0 hleft_int tendsto_id
  have hcomb : Tendsto (fun R : ℝ =>
      (∫ t in (0 : ℝ)..1, F t * Real.cos (ω * t)) -
      (∫ t in (0 : ℝ)..1, (g ((t : ℂ) + (R : ℂ) * Complex.I)).re) -
      (∫ v in (0 : ℝ)..R, (Fc (1 + (v : ℂ) * Complex.I)).im * Real.exp (-ω * v)) +
      (∫ v in (0 : ℝ)..R, (Fc ((v : ℂ) * Complex.I)).im * Real.exp (-ω * v)))
      atTop (𝓝 ((∫ t in (0 : ℝ)..1, F t * Real.cos (ω * t)) - 0 -
        (∫ v in Ioi (0 : ℝ), (Fc (1 + (v : ℂ) * Complex.I)).im * Real.exp (-ω * v)) +
        (∫ v in Ioi (0 : ℝ), (Fc ((v : ℂ) * Complex.I)).im * Real.exp (-ω * v)))) :=
    ((tendsto_const_nhds.sub htop_lim).sub hright_lim).add hleft_lim
  have hzero : Tendsto (fun R : ℝ =>
      (∫ t in (0 : ℝ)..1, F t * Real.cos (ω * t)) -
      (∫ t in (0 : ℝ)..1, (g ((t : ℂ) + (R : ℂ) * Complex.I)).re) -
      (∫ v in (0 : ℝ)..R, (Fc (1 + (v : ℂ) * Complex.I)).im * Real.exp (-ω * v)) +
      (∫ v in (0 : ℝ)..R, (Fc ((v : ℂ) * Complex.I)).im * Real.exp (-ω * v)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; exact (hrect R hR).symm)
  have heq0 := tendsto_nhds_unique hcomb hzero
  have hsub_int : (∫ v in Ioi (0 : ℝ), (Fc (1 + (v : ℂ) * Complex.I)).im * Real.exp (-ω * v)) -
      (∫ v in Ioi (0 : ℝ), (Fc ((v : ℂ) * Complex.I)).im * Real.exp (-ω * v)) =
      ∫ v in Ioi (0 : ℝ), (Fc (1 + (v : ℂ) * Complex.I) - Fc ((v : ℂ) * Complex.I)).im * Real.exp (-ω * v) := by
    rw [← MeasureTheory.integral_sub hright_int hleft_int]
    congr 1; funext v; simp [sub_mul]
  linarith

/-- Geometric series identity `∑' r : ℕ, exp (-(r+1) * a) = 1 / (exp a - 1)` for `a > 0`. -/
lemma tsum_exp_neg_succ (a : ℝ) (ha : 0 < a) :
    (∑' r : ℕ, Real.exp (-((r + 1 : ℕ) : ℝ) * a)) = 1 / (Real.exp a - 1) := by
  have hr_lt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_nn : 0 ≤ Real.exp (-a) := Real.exp_nonneg _
  have hgeom := hasSum_geometric_of_lt_one hr_nn hr_lt
  have h1 := hgeom.mul_left (Real.exp (-a))
  have hval : Real.exp (-a) * (1 - Real.exp (-a))⁻¹ = 1 / (Real.exp a - 1) := by
    have hpos : 0 < Real.exp a := Real.exp_pos a
    have hgt1 : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
    rw [Real.exp_neg]
    field_simp [hpos.ne', (show Real.exp a - 1 ≠ 0 by linarith)]
  rw [hval] at h1
  rw [← h1.tsum_eq]
  congr 1; funext r
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- Master Abel-Plana formula for `trapezoidal_error f0 M 0 1`. -/
lemma abel_plana_error (M : ℕ) (hM : 0 < M) (Fc : ℂ → ℂ) (f0 f1 f2 : ℝ → ℝ)
    (hc0 : ContinuousOn f0 (Icc 0 1)) (hc1 : ContinuousOn f1 (Icc 0 1))
    (hd01 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f0 (f1 t) t)
    (hd12 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f1 (f2 t) t)
    (hi2 : IntervalIntegrable f2 volume 0 1)
    (hF_real : ∀ t ∈ Icc (0 : ℝ) 1, Fc (t : ℂ) = (f0 t : ℂ))
    (hFc_cont : ∀ R : ℝ, 0 ≤ R → ContinuousOn Fc (uIcc (0 : ℝ) 1 ×ℂ uIcc 0 R))
    (hFc_diff : ∀ R : ℝ, 0 < R → DifferentiableOn ℂ Fc (Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioo 0 R))
    (hFc_growth : ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im →
      ‖Fc z‖ ≤ C * (1 + ‖z‖ ^ K))
    (hdiff_bound : ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, 1 ≤ K ∧ ∀ v : ℝ, 0 < v →
      |(Fc (1 + (v : ℂ) * Complex.I) - Fc ((v : ℂ) * Complex.I)).im| ≤ C * (v + v ^ K))
    (hright_meas : ContinuousOn (fun v : ℝ => (Fc (1 + (v : ℂ) * Complex.I)).im) (Ioi 0))
    (hleft_meas : ContinuousOn (fun v : ℝ => (Fc ((v : ℂ) * Complex.I)).im) (Ioi 0)) :
    trapezoidal_error f0 M 0 1 =
      2 * ∫ v in Ioi (0 : ℝ),
        (Fc (1 + (v : ℂ) * Complex.I) - Fc ((v : ℂ) * Complex.I)).im *
          (1 / (Real.exp (2 * π * (M : ℝ) * v) - 1)) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hP := poisson_trapezoidal_error M hM f0 f1 f2 hc0 hc1 hd01 hd12 hi2
  obtain ⟨Cg, hCg0, Kg, hgrowth⟩ := hFc_growth
  obtain ⟨Cd, hCd0, Kd, hKd1, hdb⟩ := hdiff_bound
  have hside_int : ∀ (ω : ℝ), 0 < ω →
      IntegrableOn (fun v : ℝ => (Fc (1 + (v : ℂ) * Complex.I)).im * Real.exp (-ω * v)) (Ioi 0) volume ∧
      IntegrableOn (fun v : ℝ => (Fc ((v : ℂ) * Complex.I)).im * Real.exp (-ω * v)) (Ioi 0) volume := by
    intro ω hω
    have hmaj : IntegrableOn (fun v : ℝ =>
        (Cg * (1 + 2 ^ Kg) + Cg * 2 ^ Kg * v ^ Kg) * Real.exp (-ω * v)) (Ioi 0) volume := by
      have h0 := (integrableOn_pow_mul_exp_neg_Ioi 0 ω hω).const_mul (Cg * (1 + 2 ^ Kg))
      have hK := (integrableOn_pow_mul_exp_neg_Ioi Kg ω hω).const_mul (Cg * 2 ^ Kg)
      exact IntegrableOn.congr_fun (Integrable.add h0 hK)
        (fun v _ => by simp only [Pi.add_apply, pow_zero, one_mul]; ring) measurableSet_Ioi
    constructor
    · refine hmaj.mono' ((hright_meas.aestronglyMeasurable measurableSet_Ioi).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := hv
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      let z : ℂ := 1 + (v : ℂ) * Complex.I
      have hzn : ‖z‖ ≤ 1 + v := by
        calc
          ‖z‖ ≤ ‖(1 : ℂ)‖ + ‖(v : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = 1 + v := by simp [abs_of_pos hv0]
      have hpow : (1 + v) ^ Kg ≤ 2 ^ Kg * (1 + v ^ Kg) := by
        by_cases hv1 : v ≤ 1
        · calc
            (1 + v) ^ Kg ≤ (1 + 1) ^ Kg := by gcongr
            _ = 2 ^ Kg * 1 := by ring
            _ ≤ 2 ^ Kg * (1 + v ^ Kg) := by gcongr; linarith [pow_nonneg hv0.le Kg]
        · have hv1' : 1 ≤ v := le_of_not_ge hv1
          calc
            (1 + v) ^ Kg ≤ (v + v) ^ Kg := by gcongr
            _ = 2 ^ Kg * v ^ Kg := by rw [← two_mul, mul_pow]
            _ ≤ 2 ^ Kg * (1 + v ^ Kg) := by gcongr; linarith
      calc
        |(Fc z).im| ≤ ‖Fc z‖ := Complex.abs_im_le_norm _
        _ ≤ Cg * (1 + ‖z‖ ^ Kg) := hgrowth z (by simp [z]) (by simp [z, hv0.le])
        _ ≤ Cg * (1 + (1 + v) ^ Kg) := by gcongr
        _ ≤ Cg * (1 + 2 ^ Kg * (1 + v ^ Kg)) := by gcongr
        _ = Cg * (1 + 2 ^ Kg) + Cg * 2 ^ Kg * v ^ Kg := by ring
    · refine hmaj.mono' ((hleft_meas.aestronglyMeasurable measurableSet_Ioi).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := hv
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      let z : ℂ := (v : ℂ) * Complex.I
      have hzn : ‖z‖ = v := by simp [z, abs_of_pos hv0]
      have h2K : (1 : ℝ) ≤ 2 ^ Kg := one_le_pow₀ (by norm_num)
      calc
        |(Fc z).im| ≤ ‖Fc z‖ := Complex.abs_im_le_norm _
        _ ≤ Cg * (1 + ‖z‖ ^ Kg) := hgrowth z (by simp [z]) (by simp [z, hv0.le])
        _ = Cg * (1 + v ^ Kg) := by rw [hzn]
        _ ≤ Cg * (1 + 2 ^ Kg) + Cg * 2 ^ Kg * v ^ Kg := by
            have h1 : 0 ≤ Cg * 2 ^ Kg := by positivity
            have h2 : Cg * v ^ Kg ≤ Cg * 2 ^ Kg * v ^ Kg := by
              have hcv : 0 ≤ Cg * v ^ Kg := mul_nonneg hCg0 (pow_nonneg hv0.le Kg)
              nlinarith [hcv, h2K]
            linarith
  have hcos_eq : ∀ r : ℕ,
      (∫ t in (0 : ℝ)..1, f0 t * Real.cos (2 * π * ((r + 1 : ℕ) : ℝ) * (M : ℝ) * t)) =
      ∫ v in Ioi (0 : ℝ),
        (Fc (1 + (v : ℂ) * Complex.I) - Fc ((v : ℂ) * Complex.I)).im *
          Real.exp (-(2 * π * ((r + 1 : ℕ) : ℝ) * (M : ℝ)) * v) := by
    intro r
    let ω : ℝ := 2 * π * ((r + 1 : ℕ) : ℝ) * (M : ℝ)
    have hω : 0 < ω := by dsimp only [ω]; positivity
    have hω_eq : ω = 0 + ((((r + 1) * M : ℕ) : ℤ) : ℝ) * (2 * π) := by
      dsimp only [ω]; push_cast; ring
    have hsin : Real.sin ω = 0 := by rw [hω_eq, Real.sin_add_int_mul_two_pi, Real.sin_zero]
    have hcos : Real.cos ω = 1 := by rw [hω_eq, Real.cos_add_int_mul_two_pi, Real.cos_zero]
    have ⟨hr_int, hl_int⟩ := hside_int ω hω
    exact contour_cos_eq_Ioi Fc f0 ω hω hsin hcos hF_real hFc_cont hFc_diff
      ⟨Cg, hCg0, Kg, hgrowth⟩ hr_int hl_int
  let Fterm : ℕ → ℝ → ℝ := fun r v =>
    (Fc (1 + (v : ℂ) * Complex.I) - Fc ((v : ℂ) * Complex.I)).im *
      Real.exp (-(2 * π * ((r + 1 : ℕ) : ℝ) * (M : ℝ)) * v)
  have hFterm_int : ∀ r : ℕ, Integrable (Fterm r) (volume.restrict (Ioi (0 : ℝ))) := by
    intro r
    let ω : ℝ := 2 * π * ((r + 1 : ℕ) : ℝ) * (M : ℝ)
    have ⟨hr_int, hl_int⟩ := hside_int ω (by dsimp only [ω]; positivity)
    refine (hr_int.sub hl_int).congr_fun (fun v _ => ?_) measurableSet_Ioi
    dsimp only [Fterm, ω]
    simp [sub_mul]
  have hFterm_sum : Summable (fun r : ℕ => ∫ v in Ioi (0 : ℝ), ‖Fterm r v‖) := by
    let B0 : ℝ := 2 * π * (M : ℝ)
    have hB0 : 0 < B0 := by dsimp only [B0]; positivity
    have hbase : Summable (fun r : ℕ =>
        (Cd * (1 / B0 ^ 2 + (Nat.factorial Kd : ℝ) / B0 ^ (Kd + 1))) *
          (1 / ((r + 1 : ℕ) : ℝ) ^ 2)) := by
      have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
      exact (hs.comp_injective Nat.succ_injective).mul_left _
    refine Summable.of_nonneg_of_le
      (fun r => setIntegral_nonneg measurableSet_Ioi (fun _ _ => norm_nonneg _)) ?_ hbase
    intro r
    let ω : ℝ := B0 * ((r + 1 : ℕ) : ℝ)
    have hω : 0 < ω := by dsimp only [ω]; positivity
    have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    have hdom_int : IntegrableOn (fun v : ℝ => Cd * (v + v ^ Kd) * Real.exp (-ω * v)) (Ioi 0) volume := by
      have h1 := (integrableOn_pow_mul_exp_neg_Ioi 1 ω hω).const_mul Cd
      have hK := (integrableOn_pow_mul_exp_neg_Ioi Kd ω hω).const_mul Cd
      exact IntegrableOn.congr_fun (Integrable.add h1 hK)
        (fun v _ => by simp only [Pi.add_apply, pow_one]; ring) measurableSet_Ioi
    have hle1 : (∫ v in Ioi (0 : ℝ), ‖Fterm r v‖) ≤
        ∫ v in Ioi (0 : ℝ), Cd * (v + v ^ Kd) * Real.exp (-ω * v) := by
      refine setIntegral_mono_on (hFterm_int r).norm hdom_int measurableSet_Ioi ?_
      intro v hv
      have hv0 : 0 < v := hv
      dsimp only [Fterm, ω, B0]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _),
        show -(2 * π * ((r + 1 : ℕ) : ℝ) * (M : ℝ)) * v = -(2 * π * (M : ℝ) * ((r + 1 : ℕ) : ℝ)) * v by ring]
      exact mul_le_mul_of_nonneg_right (hdb v hv0) (Real.exp_nonneg _)
    have hdom_eval : (∫ v in Ioi (0 : ℝ), Cd * (v + v ^ Kd) * Real.exp (-ω * v)) =
        Cd * (1 / ω ^ 2 + (Nat.factorial Kd : ℝ) / ω ^ (Kd + 1)) := by
      have heq : (fun v : ℝ => Cd * (v + v ^ Kd) * Real.exp (-ω * v)) =
          fun v => Cd * (v ^ 1 * Real.exp (-ω * v)) + Cd * (v ^ Kd * Real.exp (-ω * v)) := by
        funext v; ring
      rw [heq, MeasureTheory.integral_add
        ((integrableOn_pow_mul_exp_neg_Ioi 1 ω hω).const_mul Cd)
        ((integrableOn_pow_mul_exp_neg_Ioi Kd ω hω).const_mul Cd),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        integral_Ioi_pow_mul_exp_neg 1 ω hω, integral_Ioi_pow_mul_exp_neg Kd ω hω]
      norm_num [Nat.factorial]
      ring
    rw [hdom_eval] at hle1
    refine hle1.trans ?_
    have hrK : ((r + 1 : ℕ) : ℝ) ^ 2 ≤ ((r + 1 : ℕ) : ℝ) ^ (Kd + 1) :=
      pow_le_pow_right₀ hr1 (by omega)
    have hterm2 : (Nat.factorial Kd : ℝ) / ω ^ (Kd + 1) ≤
        ((Nat.factorial Kd : ℝ) / B0 ^ (Kd + 1)) * (1 / ((r + 1 : ℕ) : ℝ) ^ 2) := by
      dsimp only [ω]
      rw [mul_pow, ← div_div, mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hrK
    have hterm1 : 1 / ω ^ 2 = (1 / B0 ^ 2) * (1 / ((r + 1 : ℕ) : ℝ) ^ 2) := by
      dsimp only [ω]; rw [mul_pow]; ring
    rw [hterm1]
    calc
      Cd * ((1 / B0 ^ 2) * (1 / ((r + 1 : ℕ) : ℝ) ^ 2) + (Nat.factorial Kd : ℝ) / ω ^ (Kd + 1))
        ≤ Cd * ((1 / B0 ^ 2) * (1 / ((r + 1 : ℕ) : ℝ) ^ 2) +
            ((Nat.factorial Kd : ℝ) / B0 ^ (Kd + 1)) * (1 / ((r + 1 : ℕ) : ℝ) ^ 2)) := by
          gcongr
      _ = Cd * (1 / B0 ^ 2 + (Nat.factorial Kd : ℝ) / B0 ^ (Kd + 1)) *
            (1 / ((r + 1 : ℕ) : ℝ) ^ 2) := by ring
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hFterm_int hFterm_sum
  rw [hP]
  congr 1
  have h1 : (∑' r : ℕ, ∫ t in (0 : ℝ)..1, f0 t * Real.cos (2 * π * ((r + 1 : ℕ) : ℝ) * (M : ℝ) * t)) =
      ∑' r : ℕ, ∫ v in Ioi (0 : ℝ), Fterm r v := by
    congr 1; funext r; exact hcos_eq r
  rw [h1, hswap]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv0 : 0 < v := hv
  dsimp only [Fterm]
  rw [tsum_mul_left]
  congr 1
  have ha : 0 < 2 * π * (M : ℝ) * v := by positivity
  rw [← tsum_exp_neg_succ (2 * π * (M : ℝ) * v) ha]
  congr 1; funext r
  congr 1; ring


/-! ## Section 4: Elementary log, exp, and rational power bounds -/

lemma log_one_add_div_one_sub_bounds (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) := by
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ => Real.log ((1 + u) / (1 - u))) (2 / (1 - s ^ 2)) s := by
    intro s hs
    have h1p : 0 < 1 + s := by linarith [hs.1]
    have h1m : 0 < 1 - s := by linarith [hs.2]
    have hdiv : HasDerivAt (fun u : ℝ => (1 + u) / (1 - u))
        ((1 * (1 - s) - (1 + s) * (-1)) / (1 - s) ^ 2) s := by
      have ha : HasDerivAt (fun u : ℝ => 1 + u) 1 s := (hasDerivAt_id s).const_add 1
      have hb : HasDerivAt (fun u : ℝ => 1 - u) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
      exact ha.div hb h1m.ne'
    have hlog := hdiv.log (div_pos h1p h1m).ne'
    refine hlog.congr_deriv ?_
    have h1s2 : 1 - s ^ 2 ≠ 0 := by nlinarith [h1p, h1m]
    field_simp [h1p.ne', h1m.ne', h1s2]
    ring
  have hc : ContinuousOn (fun s : ℝ => 2 / (1 - s ^ 2)) (Icc 0 t) := by
    apply ContinuousOn.div continuousOn_const
    · exact (continuous_const.sub (continuous_pow 2)).continuousOn
    · intro s hs; nlinarith [hs.1, hs.2]
  have hint : (∫ s in (0 : ℝ)..t, 2 / (1 - s ^ 2)) = Real.log ((1 + t) / (1 - t)) := by
    have h := integral_eq_sub_of_hasDerivAt (fun s hs => hd s (by simpa [Set.uIcc_of_le ht0] using hs))
      (hc.intervalIntegrable_of_Icc ht0)
    simpa using h
  have hlo_int : (∫ s in (0 : ℝ)..t, 2 * (1 + s ^ 2 + s ^ 4)) = 2 * (t + t ^ 3 / 3 + t ^ 5 / 5) := by
    have h := integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5))
      (f' := fun s : ℝ => 2 * (1 + s ^ 2 + s ^ 4))
      (fun s _ => by
        have h1 := hasDerivAt_id s
        have h3 := (hasDerivAt_pow 3 s).div_const 3
        have h5 := (hasDerivAt_pow 5 s).div_const 5
        exact (((h1.add h3).add h5).const_mul 2).congr_deriv (by ring))
      ((by fun_prop : Continuous fun s : ℝ => 2 * (1 + s ^ 2 + s ^ 4)).intervalIntegrable 0 t)
    simpa using h
  have hhi_int : (∫ s in (0 : ℝ)..t, 2 * (1 + s ^ 2 + s ^ 4 + s ^ 6 / (1 - t ^ 2))) =
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) := by
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht0, ht1]
    have h := integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / (7 * (1 - t ^ 2))))
      (f' := fun s : ℝ => 2 * (1 + s ^ 2 + s ^ 4 + s ^ 6 / (1 - t ^ 2)))
      (fun s _ => by
        have h1 := hasDerivAt_id s
        have h3 := (hasDerivAt_pow 3 s).div_const 3
        have h5 := (hasDerivAt_pow 5 s).div_const 5
        have h7 := (hasDerivAt_pow 7 s).div_const (7 * (1 - t ^ 2))
        exact ((((h1.add h3).add h5).add h7).const_mul 2).congr_deriv (by field_simp [h1t2]; ring))
      ((by fun_prop : Continuous fun s : ℝ => 2 * (1 + s ^ 2 + s ^ 4 + s ^ 6 / (1 - t ^ 2))).intervalIntegrable 0 t)
    simpa using h
  constructor
  · rw [← hint, ← hlo_int]
    refine intervalIntegral.integral_mono_on ht0
      ((by fun_prop : Continuous fun s : ℝ => 2 * (1 + s ^ 2 + s ^ 4)).intervalIntegrable 0 t)
      (hc.intervalIntegrable_of_Icc ht0) ?_
    intro s hs
    have h1s2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    rw [le_div_iff₀ h1s2]
    have hpow : 0 ≤ s ^ 6 := by positivity
    nlinarith [hpow]
  · rw [← hint, ← hhi_int]
    refine intervalIntegral.integral_mono_on ht0
      (hc.intervalIntegrable_of_Icc ht0)
      ((by fun_prop : Continuous fun s : ℝ => 2 * (1 + s ^ 2 + s ^ 4 + s ^ 6 / (1 - t ^ 2))).intervalIntegrable 0 t) ?_
    intro s hs
    have h1s2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht0, ht1]
    have hle : 1 - t ^ 2 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    rw [div_le_iff₀ h1s2]
    have hq : s ^ 6 ≤ s ^ 6 / (1 - t ^ 2) * (1 - s ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1t2]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    nlinarith [hq]

lemma two_mul_le_log_one_add_div_one_sub (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t ≤ Real.log ((1 + t) / (1 - t)) := by
  have h := (log_one_add_div_one_sub_bounds t ht0 ht1).1
  have h3 : 0 ≤ t ^ 3 / 3 := by positivity
  have h5 : 0 ≤ t ^ 5 / 5 := by positivity
  linarith

lemma log_two_bounds : (34657 / 50000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (13863 / 20000 : ℝ) := by
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

lemma log_three_bounds : (5493 / 5000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (54931 / 50000 : ℝ) := by
  have h := log_one_add_div_one_sub_bounds (1 / 5) (by norm_num) (by norm_num)
  have heq : ((1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ))) = 3 / 2 := by norm_num
  rw [heq, Real.log_div (by norm_num) (by norm_num)] at h
  have h2 := log_two_bounds
  constructor <;> linarith [h.1, h.2, h2.1, h2.2]

lemma log_five_bounds : (80471 / 50000 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ (32189 / 20000 : ℝ) := by
  have h := log_one_add_div_one_sub_bounds (1 / 9) (by norm_num) (by norm_num)
  have heq : ((1 + (1 / 9 : ℝ)) / (1 - (1 / 9 : ℝ))) = 5 / 4 := by norm_num
  rw [heq, Real.log_div (by norm_num) (by norm_num),
    show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at h
  have h2 := log_two_bounds
  constructor <;> linarith [h.1, h.2, h2.1, h2.2]

lemma log_seven_bounds : (194589 / 100000 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ (194593 / 100000 : ℝ) := by
  have h := log_one_add_div_one_sub_bounds (1 / 13) (by norm_num) (by norm_num)
  have heq : ((1 + (1 / 13 : ℝ)) / (1 - (1 / 13 : ℝ))) = 7 / 6 := by norm_num
  rw [heq, Real.log_div (by norm_num) (by norm_num),
    show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  constructor <;> linarith [h.1, h.2, h2.1, h2.2, h3.1, h3.2]

lemma exp_taylor3_neg (t : ℝ) (ht : t ≤ 0) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t ∧
    Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 := by
  have h1 : ∀ u : ℝ, 1 + u ≤ Real.exp u := fun u => by linarith [Real.add_one_le_exp u]
  have h2 : ∀ u ≤ (0 : ℝ), Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
    intro u hu
    have hm : MonotoneOn (fun s : ℝ => Real.exp s - (1 + s + s ^ 2 / 2)) (Iic 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic 0)
      · exact (Real.continuous_exp.sub (by fun_prop)).continuousOn
      · exact fun s _ => ((Real.hasDerivAt_exp s).sub
          (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).add
            ((hasDerivAt_pow 2 s).div_const 2))).differentiableAt.differentiableWithinAt
      · intro s _
        have hd : HasDerivAt (fun r : ℝ => Real.exp r - (1 + r + r ^ 2 / 2))
            (Real.exp s - (1 + s)) s :=
          ((Real.hasDerivAt_exp s).sub
            (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).add
              ((hasDerivAt_pow 2 s).div_const 2))).congr_deriv (by ring)
        rw [hd.deriv]; linarith [h1 s]
    have hle := hm hu (le_refl (0 : ℝ)) hu
    simp at hle; linarith
  have h3 : ∀ u ≤ (0 : ℝ), 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
    intro u hu
    have hm : AntitoneOn (fun s : ℝ => Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6)) (Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
      · exact (Real.continuous_exp.sub (by fun_prop)).continuousOn
      · exact fun s _ => ((Real.hasDerivAt_exp s).sub
          ((((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).add
            ((hasDerivAt_pow 2 s).div_const 2)).add
              ((hasDerivAt_pow 3 s).div_const 6))).differentiableAt.differentiableWithinAt
      · intro s hs
        have hd : HasDerivAt (fun r : ℝ => Real.exp r - (1 + r + r ^ 2 / 2 + r ^ 3 / 6))
            (Real.exp s - (1 + s + s ^ 2 / 2)) s :=
          ((Real.hasDerivAt_exp s).sub
            ((((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).add
              ((hasDerivAt_pow 2 s).div_const 2)).add
                ((hasDerivAt_pow 3 s).div_const 6))).congr_deriv (by ring)
        rw [hd.deriv]
        have hs0 : s ≤ 0 := (interior_subset hs : s ∈ Set.Iic 0)
        linarith [h2 s hs0]
    have hle := hm hu (le_refl (0 : ℝ)) hu
    simp at hle; linarith
  have h4 : ∀ u ≤ (0 : ℝ), Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 := by
    intro u hu
    have hm : MonotoneOn (fun s : ℝ => Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24)) (Iic 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic 0)
      · exact (Real.continuous_exp.sub (by fun_prop)).continuousOn
      · exact fun s _ => ((Real.hasDerivAt_exp s).sub
          (((((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).add
            ((hasDerivAt_pow 2 s).div_const 2)).add
              ((hasDerivAt_pow 3 s).div_const 6)).add
                ((hasDerivAt_pow 4 s).div_const 24))).differentiableAt.differentiableWithinAt
      · intro s hs
        have hd : HasDerivAt (fun r : ℝ => Real.exp r - (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24))
            (Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6)) s :=
          ((Real.hasDerivAt_exp s).sub
            (((((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).add
              ((hasDerivAt_pow 2 s).div_const 2)).add
                ((hasDerivAt_pow 3 s).div_const 6)).add
                  ((hasDerivAt_pow 4 s).div_const 24))).congr_deriv (by ring)
        rw [hd.deriv]
        have hs0 : s ≤ 0 := (interior_subset hs : s ∈ Set.Iic 0)
        linarith [h3 s hs0]
    have hle := hm hu (le_refl (0 : ℝ)) hu
    simp at hle; linarith
  exact ⟨h3 t ht, h4 t ht⟩

lemma exp_taylor_upper_on_Icc (n : ℕ) (M C : ℝ) (hM : 0 ≤ M)
    (hC : ∀ s ∈ Icc (0 : ℝ) M, Real.exp s ≤ C) :
    ∀ t ∈ Icc (0 : ℝ) M,
      Real.exp t ≤ (∑ j ∈ range n, t ^ j / (Nat.factorial j : ℝ)) + C * t ^ n / (Nat.factorial n : ℝ) := by
  induction n with
  | zero =>
    intro t ht; simp [hC t ht]
  | succ k ih =>
    intro t ht
    let g : ℝ → ℝ := fun s =>
      (∑ j ∈ range (k + 1), s ^ j / (Nat.factorial j : ℝ)) +
        C * s ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) - Real.exp s
    have hgd : ∀ s : ℝ, HasDerivAt g
        ((∑ j ∈ range k, s ^ j / (Nat.factorial j : ℝ)) +
          C * s ^ k / (Nat.factorial k : ℝ) - Real.exp s) s := by
      intro s
      have hs : HasDerivAt (fun r : ℝ => ∑ j ∈ range (k + 1), r ^ j / (Nat.factorial j : ℝ))
          (∑ j ∈ range (k + 1), ((j : ℝ) * s ^ (j - 1)) / (Nat.factorial j : ℝ)) s := by
        apply HasDerivAt.fun_sum
        intro j _
        exact (hasDerivAt_pow j s).div_const _
      have hrem : HasDerivAt (fun r : ℝ => C * r ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
          (C * s ^ k / (Nat.factorial k : ℝ)) s := by
        have h1 := ((hasDerivAt_pow (k + 1) s).const_mul C).div_const (Nat.factorial (k + 1) : ℝ)
        refine h1.congr_deriv ?_
        have hf : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfk0 : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        have hk10 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [Nat.add_sub_cancel, hf]
        push_cast
        field_simp [hfk0, hk10]
      refine ((hs.add hrem).sub (Real.hasDerivAt_exp s)).congr_deriv ?_
      have hshift : (∑ j ∈ range (k + 1), ((j : ℝ) * s ^ (j - 1)) / (Nat.factorial j : ℝ)) =
          ∑ j ∈ range k, s ^ j / (Nat.factorial j : ℝ) := by
        rw [sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        apply sum_congr rfl
        intro j _
        have hf : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfj0 : (Nat.factorial j : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
        have hj10 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [Nat.add_sub_cancel, hf]
        push_cast
        field_simp [hfj0, hj10]
      rw [hshift]
    have hmono : MonotoneOn g (Icc 0 M) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 M)
      · exact (fun s _ => (hgd s).continuousAt.continuousWithinAt)
      · exact fun s _ => (hgd s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hgd s).deriv]
        have hs' : s ∈ Icc (0 : ℝ) M := interior_subset hs
        linarith [ih s hs']
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      rw [sum_range_succ']
      simp [Nat.factorial]
    have hle := hmono ⟨le_refl 0, hM⟩ ht ht.1
    rw [hg0] at hle
    dsimp only [g] at hle
    linarith

lemma exp_taylor3_pos (t M : ℝ) (ht0 : 0 ≤ t) (htM : t ≤ M) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t ∧
    Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + Real.exp M * t ^ 4 / 24 := by
  constructor
  · have h := Real.sum_le_exp_of_nonneg ht0 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  · have h := exp_taylor_upper_on_Icc 4 M (Real.exp M) (ht0.trans htM)
      (fun s hs => Real.exp_le_exp.mpr hs.2) t ⟨ht0, htM⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith

lemma exp_pos_bounds_5 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 ≤ Real.exp t ∧
    Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 360 := by
  constructor
  · have h := Real.sum_le_exp_of_nonneg ht0 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  · have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
        rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by ring]
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h := exp_taylor_upper_on_Icc 6 (1 / 2) 2 (by norm_num)
      (fun s hs => (Real.exp_le_exp.mpr hs.2).trans hexp_half) t ⟨ht0, ht1⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith

lemma exp_neg_bounds_scaled (a : ℝ) (m : ℕ) (hm : 0 < m) (ha0 : 0 ≤ a) (ha : a ≤ (m : ℝ) / 2) :
    let t := a / (m : ℝ)
    let L := 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120
    let U := L + t ^ 6 / 360
    1 / U ^ m ≤ Real.exp (-a) ∧ Real.exp (-a) ≤ 1 / L ^ m := by
  dsimp only
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have ht0 : 0 ≤ a / (m : ℝ) := div_nonneg ha0 hm0.le
  have ht1 : a / (m : ℝ) ≤ 1 / 2 := (div_le_iff₀ hm0).mpr (by linarith)
  have hb := exp_pos_bounds_5 (a / (m : ℝ)) ht0 ht1
  have hLpos : 0 < 1 + a / (m : ℝ) + (a / (m : ℝ)) ^ 2 / 2 + (a / (m : ℝ)) ^ 3 / 6 +
      (a / (m : ℝ)) ^ 4 / 24 + (a / (m : ℝ)) ^ 5 / 120 := by positivity
  have hUpos : 0 < 1 + a / (m : ℝ) + (a / (m : ℝ)) ^ 2 / 2 + (a / (m : ℝ)) ^ 3 / 6 +
      (a / (m : ℝ)) ^ 4 / 24 + (a / (m : ℝ)) ^ 5 / 120 + (a / (m : ℝ)) ^ 6 / 360 := by positivity
  have hpow_eq : (Real.exp (a / (m : ℝ))) ^ m = Real.exp a := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [hm0.ne']
  have hlo : (1 + a / (m : ℝ) + (a / (m : ℝ)) ^ 2 / 2 + (a / (m : ℝ)) ^ 3 / 6 +
      (a / (m : ℝ)) ^ 4 / 24 + (a / (m : ℝ)) ^ 5 / 120) ^ m ≤ Real.exp a := by
    rw [← hpow_eq]; exact pow_le_pow_left₀ hLpos.le hb.1 m
  have hhi : Real.exp a ≤ (1 + a / (m : ℝ) + (a / (m : ℝ)) ^ 2 / 2 + (a / (m : ℝ)) ^ 3 / 6 +
      (a / (m : ℝ)) ^ 4 / 24 + (a / (m : ℝ)) ^ 5 / 120 + (a / (m : ℝ)) ^ 6 / 360) ^ m := by
    rw [← hpow_eq]; exact pow_le_pow_left₀ (Real.exp_nonneg _) hb.2 m
  rw [Real.exp_neg, ← one_div]
  exact ⟨one_div_le_one_div_of_le (Real.exp_pos a) hhi,
         one_div_le_one_div_of_le (pow_pos hLpos m) hlo⟩

lemma rpow_quarter_le (q r : ℝ) (n : ℕ) (hq : 0 ≤ q) (hr : 0 ≤ r) (h : q ^ n ≤ r ^ 4) :
    q ^ ((n : ℝ) / 4) ≤ r := by
  have h4 : (q ^ ((n : ℝ) / 4)) ^ (4 : ℕ) ≤ r ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast (q ^ ((n : ℝ) / 4)) 4, ← Real.rpow_mul hq]
    have he : ((n : ℝ) / 4) * (4 : ℕ) = (n : ℝ) := by push_cast; ring
    rw [he, Real.rpow_natCast]
    exact h
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hq _) hr (by decide : 4 ≠ 0)).mp h4

lemma le_rpow_quarter (q r : ℝ) (n : ℕ) (hq : 0 ≤ q) (hr : 0 ≤ r) (h : r ^ 4 ≤ q ^ n) :
    r ≤ q ^ ((n : ℝ) / 4) := by
  have h4 : r ^ (4 : ℕ) ≤ (q ^ ((n : ℝ) / 4)) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast (q ^ ((n : ℝ) / 4)) 4, ← Real.rpow_mul hq]
    have he : ((n : ℝ) / 4) * (4 : ℕ) = (n : ℝ) := by push_cast; ring
    rw [he, Real.rpow_natCast]
    exact h
  exact (pow_le_pow_iff_left₀ hr (Real.rpow_nonneg hq _) (by decide : 4 ≠ 0)).mp h4


/-! ## Section 5: Regime 1 (`7/2 <= x <= 9/2`, all `n >= 4`) -/

/-- Exact `B_4 = -1/30` centered fourth-order trapezoidal error for log-polynomials on `[0, 1]`. -/
lemma fourth_error_B4 (n : ℕ) (p A B C : ℝ) (hp : 3 < p) :
    let F := fun (q a b c t : ℝ) => t ^ q * (a * Real.log t ^ 2 + b * Real.log t + c)
    let eA := ((n : ℝ) + 1) ^ 2 * trapezoidal_error (F p A B C) (n + 1) 0 1
    let c3 := 6 * (p - 1) * A + (3 * p ^ 2 - 6 * p + 2) * B + p * (p - 1) * (p - 2) * C
    let prod4 := p * (p - 1) * (p - 2) * (p - 3)
    let prod4' := (p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
        p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)
    let prod4'' := 2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
        p * (p - 3) + p * (p - 2) + p * (p - 1))
    let f4 := F (p - 4) (prod4 * A) (prod4 * B + 2 * prod4' * A)
        (prod4 * C + prod4' * B + prod4'' * A)
    |eA - (B + p * C) / 12 + c3 / (720 * ((n : ℝ) + 1) ^ 2)| ≤
      (∫ t in (0 : ℝ)..1, |f4 t|) / (720 * ((n : ℝ) + 1) ^ 2) := by
  dsimp only
  let F := fun (q a b c t : ℝ) => t ^ q * (a * Real.log t ^ 2 + b * Real.log t + c)
  let N := n + 1
  have hN : 0 < N := Nat.succ_pos n
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNN : (N : ℝ) = (n : ℝ) + 1 := by simp [N]
  let a1 := p * A; let b1 := 2 * A + p * B; let c1 := B + p * C
  let a2 := (p - 1) * a1; let b2 := 2 * a1 + (p - 1) * b1; let c2 := b1 + (p - 1) * c1
  let a3 := (p - 1 - 1) * a2; let b3 := 2 * a2 + (p - 1 - 1) * b2; let c3' := b2 + (p - 1 - 1) * c2
  let a4 := (p - 1 - 1 - 1) * a3; let b4 := 2 * a3 + (p - 1 - 1 - 1) * b3; let c4 := b3 + (p - 1 - 1 - 1) * c3'
  have hcomp := TrapezoidFourth.composite_error N hN (F p A B C)
    (F (p - 1) a1 b1 c1) (F (p - 1 - 1) a2 b2 c2) (F (p - 1 - 1 - 1) a3 b3 c3')
    (F (p - 1 - 1 - 1 - 1) a4 b4 c4)
    (PowerSumCurvatureRegion.contF _ _ _ _ (by linarith))
    (PowerSumCurvatureRegion.contF _ _ _ _ (by linarith))
    (PowerSumCurvatureRegion.contF _ _ _ _ (by linarith))
    (PowerSumCurvatureRegion.contF _ _ _ _ (by linarith))
    (fun t ht => PowerSumCurvatureRegion.derivF _ _ _ _ t ht.1)
    (fun t ht => PowerSumCurvatureRegion.derivF _ _ _ _ t ht.1)
    (fun t ht => PowerSumCurvatureRegion.derivF _ _ _ _ t ht.1)
    (fun t ht => PowerSumCurvatureRegion.derivF _ _ _ _ t ht.1)
    (PowerSumCurvatureRegion.intF _ _ _ _ (by linarith))
  let f4 := F (p - 4) (p * (p - 1) * (p - 2) * (p - 3) * A)
    (p * (p - 1) * (p - 2) * (p - 3) * B +
      2 * ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
        p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * A)
    (p * (p - 1) * (p - 2) * (p - 3) * C +
      ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
        p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * B +
      2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
        p * (p - 3) + p * (p - 2) + p * (p - 1)) * A)
  have hf4_eq : F (p - 1 - 1 - 1 - 1) a4 b4 c4 = f4 := by
    funext t; dsimp only [F, f4, a4, b4, c4, a3, b3, c3', a2, b2, c2, a1, b1, c1]
    rw [show p - 1 - 1 - 1 - 1 = p - 4 by ring]; ring
  rw [hf4_eq] at hcomp
  have hf1_0 : F (p - 1) a1 b1 c1 0 = 0 := by simp [F, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  have hf1_1 : F (p - 1) a1 b1 c1 1 = B + p * C := by simp [F, c1]
  rw [hf1_0, hf1_1, sub_zero] at hcomp
  have hi4 : IntervalIntegrable f4 volume 0 1 := PowerSumCurvatureRegion.intF _ _ _ _ (by linarith)
  have hint_f4 : (∫ t in (0 : ℝ)..1, f4 t) =
      6 * (p - 1) * A + (3 * p ^ 2 - 6 * p + 2) * B + p * (p - 1) * (p - 2) * C := by
    have hftc := integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
      (PowerSumCurvatureRegion.contF (p - 1 - 1 - 1) a3 b3 c3' (by linarith))
      (fun t ht => (PowerSumCurvatureRegion.derivF (p - 1 - 1 - 1) a3 b3 c3' t ht.1).congr_deriv
        (congr_fun hf4_eq t))
      hi4
    rw [hftc]
    have h30 : F (p - 1 - 1 - 1) a3 b3 c3' 0 = 0 := by
      simp [F, Real.zero_rpow (by linarith : p - 1 - 1 - 1 ≠ 0)]
    have h31 : F (p - 1 - 1 - 1) a3 b3 c3' 1 = c3' := by simp [F]
    change F (p - 1 - 1 - 1) a3 b3 c3' 1 - F (p - 1 - 1 - 1) a3 b3 c3' 0 = _
    rw [h30, h31, sub_zero]
    dsimp only [c3', b2, c2, a1, b1, c1]
    ring
  let Kc : ℝ → ℝ := fun t => (Int.fract ((N : ℝ) * t) * (1 - Int.fract ((N : ℝ) * t))) ^ 2 - 1 / 30
  have hKc_cont : Continuous Kc :=
    ((PowerSumCurvatureRegion.continuous_q.comp (continuous_const.mul continuous_id)).pow 2).sub continuous_const
  have hKc_bd : ∀ t : ℝ, |Kc t| ≤ 1 / 30 := by
    intro t
    let z := Int.fract ((N : ℝ) * t)
    have hz0 : 0 ≤ z := Int.fract_nonneg _
    have hz1 : z ≤ 1 := (Int.fract_lt_one _).le
    have hq0 : 0 ≤ z * (1 - z) := mul_nonneg hz0 (sub_nonneg.mpr hz1)
    have hq1 : z * (1 - z) ≤ 1 / 4 := by nlinarith [sq_nonneg (z - 1 / 2)]
    have hq2_lo : 0 ≤ (z * (1 - z)) ^ 2 := sq_nonneg _
    have hq2_hi : (z * (1 - z)) ^ 2 ≤ 1 / 16 :=
      (pow_le_pow_left₀ hq0 hq1 2).trans_eq (by norm_num)
    change |(z * (1 - z)) ^ 2 - 1 / 30| ≤ 1 / 30
    rw [abs_le]; constructor <;> linarith
  have hsplit : (∫ t in (0 : ℝ)..1,
      ((Int.fract ((N : ℝ) * t)) ^ 2 * (1 - Int.fract ((N : ℝ) * t)) ^ 2 / (N : ℝ) ^ 4) * f4 t) =
      ((1 / 30 : ℝ) * (∫ t in (0 : ℝ)..1, f4 t) + ∫ t in (0 : ℝ)..1, f4 t * Kc t) / (N : ℝ) ^ 4 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hi4.const_mul _) (hi4.mul_continuousOn hKc_cont.continuousOn), ← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [Kc]
    ring
  rw [hsplit, hint_f4] at hcomp
  have hdiff : ((n : ℝ) + 1) ^ 2 * trapezoidal_error (F p A B C) (n + 1) 0 1 -
      (B + p * C) / 12 + (6 * (p - 1) * A + (3 * p ^ 2 - 6 * p + 2) * B + p * (p - 1) * (p - 2) * C) /
        (720 * ((n : ℝ) + 1) ^ 2) =
      -(∫ t in (0 : ℝ)..1, f4 t * Kc t) / (24 * (N : ℝ) ^ 2) := by
    rw [← hNN, hcomp]
    field_simp [hN'.ne']
    ring
  rw [hdiff, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 24 * (N : ℝ) ^ 2), ← hNN]
  have hbd := PowerSumCurvatureRegion.bound_integral_mul f4 Kc (1 / 30) hi4 hKc_cont hKc_bd
  calc
    |∫ t in (0 : ℝ)..1, f4 t * Kc t| / (24 * (N : ℝ) ^ 2)
      ≤ ((∫ t in (0 : ℝ)..1, |f4 t|) * (1 / 30)) / (24 * (N : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hbd (by positivity)
    _ = (∫ t in (0 : ℝ)..1, |f4 t|) / (720 * (N : ℝ) ^ 2) := by ring

lemma abs_lin_quad_maj (a b y : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hy : 0 ≤ y) :
    |a * y - b| ≤ b + (a ^ 2 / (8 * b)) * y ^ 2 := by
  rw [abs_le]
  have h1 : 0 ≤ (a * y - 4 * b) ^ 2 := sq_nonneg _
  have h2 : a * y - b ≤ b + (a ^ 2 / (8 * b)) * y ^ 2 := by
    have h3 : 0 ≤ 8 * b * (b + (a ^ 2 / (8 * b)) * y ^ 2 - (a * y - b)) := by
      have he : 8 * b * (b + (a ^ 2 / (8 * b)) * y ^ 2 - (a * y - b)) = (a * y - 4 * b) ^ 2 := by
        field_simp [hb.ne']; ring
      rw [he]; exact h1
    nlinarith [hb]
  have h4 : -(b + (a ^ 2 / (8 * b)) * y ^ 2) ≤ a * y - b := by
    have h5 : 0 ≤ a * y := mul_nonneg ha hy
    have h6 : 0 ≤ (a ^ 2 / (8 * b)) * y ^ 2 := by positivity
    linarith
  exact ⟨h4, h2⟩

lemma abs_quad_maj (A B C y : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hy : 0 ≤ y)
    (hdisc : B ^ 2 ≤ 4 * A * C) :
    |A * y ^ 2 - 2 * B * y + C| ≤ C + A * y ^ 2 := by
  rw [abs_le]
  constructor
  · have h1 : 0 ≤ 2 * A * (2 * A * y ^ 2 - 2 * B * y + 2 * C) := by
      have he : 2 * A * (2 * A * y ^ 2 - 2 * B * y + 2 * C) =
          (2 * A * y - B) ^ 2 + (4 * A * C - B ^ 2) := by ring
      rw [he]; nlinarith [sq_nonneg (2 * A * y - B)]
    by_cases hA0 : A = 0
    · subst hA0; have hB0 : B = 0 := by nlinarith [sq_nonneg B]
      subst hB0; linarith
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      nlinarith
  · nlinarith [mul_nonneg hB hy]

lemma prod4_disc_nonneg (p : ℝ) (hp : 7 / 2 ≤ p) :
    ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
        p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) ^ 2 ≤
    4 * (p * (p - 1) * (p - 2) * (p - 3)) *
      (2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
        p * (p - 3) + p * (p - 2) + p * (p - 1))) := by
  obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma regime1A_B4_moments (n : ℕ) (p : ℝ) (hp : 7 / 2 ≤ p) :
    let F := fun (q a b c t : ℝ) => t ^ q * (a * Real.log t ^ 2 + b * Real.log t + c)
    let eA := fun a b c => ((n : ℝ) + 1) ^ 2 * trapezoidal_error (F p a b c) (n + 1) 0 1
    let N := (n : ℝ) + 1
    let P3 := p * (p - 1) * (p - 2)
    let P4p := (p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
        p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)
    let P4pp := 2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
        p * (p - 3) + p * (p - 2) + p * (p - 1))
    |eA 0 0 1 - p / 12 + P3 / (720 * N ^ 2)| ≤ P3 / (720 * N ^ 2) ∧
    |eA 0 (-1) 0 + 1 / 12 - (3 * p ^ 2 - 6 * p + 2) / (720 * N ^ 2)| ≤
      (P4p / (p - 3) + P3 ^ 2 / (4 * (p - 3) * P4p)) / (720 * N ^ 2) ∧
    |eA 1 0 0 + (6 * p - 6) / (720 * N ^ 2)| ≤
      (P4pp / (p - 3) + 2 * P3 / (p - 3) ^ 2) / (720 * N ^ 2) := by
  dsimp only
  have hp3 : 0 < p - 3 := by linarith
  have hP4 : 0 < p * (p - 1) * (p - 2) * (p - 3) := by
    have : 0 < p := by linarith
    have : 0 < p - 1 := by linarith
    have : 0 < p - 2 := by linarith
    positivity
  have hP4p : 0 < (p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
      p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2) := by
    have : 0 < p := by linarith
    have : 0 < p - 1 := by linarith
    have : 0 < p - 2 := by linarith
    positivity
  have hP4pp : 0 < 2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
      p * (p - 3) + p * (p - 2) + p * (p - 1)) := by
    have : 0 < p := by linarith
    have : 0 < p - 1 := by linarith
    have : 0 < p - 2 := by linarith
    positivity
  have hr : -1 < p - 4 := by linarith
  have h1 := fourth_error_B4 n p 0 0 1 (by linarith)
  have h2 := fourth_error_B4 n p 0 (-1) 0 (by linarith)
  have h3 := fourth_error_B4 n p 1 0 0 (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only at h1
    have hint1 : (∫ t in (0 : ℝ)..1, |t ^ (p - 4) * (p * (p - 1) * (p - 2) * (p - 3) * 0 * Real.log t ^ 2 +
        (p * (p - 1) * (p - 2) * (p - 3) * 0 + 2 * ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
          p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * 0) * Real.log t +
        (p * (p - 1) * (p - 2) * (p - 3) * 1 + ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
          p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * 0 + 2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) +
          (p - 1) * (p - 2) + p * (p - 3) + p * (p - 2) + p * (p - 1)) * 0))|) =
        p * (p - 1) * (p - 2) := by
      have hcongr : (∫ t in (0 : ℝ)..1, |t ^ (p - 4) * (p * (p - 1) * (p - 2) * (p - 3) * 0 * Real.log t ^ 2 +
          (p * (p - 1) * (p - 2) * (p - 3) * 0 + 2 * ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
            p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * 0) * Real.log t +
          (p * (p - 1) * (p - 2) * (p - 3) * 1 + ((p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
            p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)) * 0 + 2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) +
            (p - 1) * (p - 2) + p * (p - 3) + p * (p - 2) + p * (p - 1)) * 0))|) =
          ∫ t in (0 : ℝ)..1, t ^ (p - 4) * (0 * Real.log t ^ 2 + 0 * Real.log t + p * (p - 1) * (p - 2) * (p - 3)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht0 : 0 ≤ t := (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ ht).1
        simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
        rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0 _) hP4.le)]
      rw [hcongr, PowerSumCurvatureRegion.integral_poly (p - 4) 0 0 _ hr]
      rw [show p - 4 + 1 = p - 3 by ring]
      field_simp [hp3.ne']
      ring
    rw [hint1] at h1
    simpa only [mul_zero, zero_add, mul_one] using h1
  · dsimp only at h2
    let P4 := p * (p - 1) * (p - 2) * (p - 3)
    let P4p := (p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
        p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)
    have hint2 : (∫ t in (0 : ℝ)..1, |t ^ (p - 4) * (P4 * 0 * Real.log t ^ 2 +
        (P4 * (-1) + 2 * P4p * 0) * Real.log t + (P4 * 0 + P4p * (-1) +
        2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
          p * (p - 3) + p * (p - 2) + p * (p - 1)) * 0))|) ≤
        P4p / (p - 3) + (p * (p - 1) * (p - 2)) ^ 2 / (4 * (p - 3) * P4p) := by
      have hle : (∫ t in (0 : ℝ)..1, |t ^ (p - 4) * (P4 * 0 * Real.log t ^ 2 +
          (P4 * (-1) + 2 * P4p * 0) * Real.log t + (P4 * 0 + P4p * (-1) +
          2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
            p * (p - 3) + p * (p - 2) + p * (p - 1)) * 0))|) ≤
          ∫ t in (0 : ℝ)..1, t ^ (p - 4) * ((P4 ^ 2 / (8 * P4p)) * Real.log t ^ 2 + 0 * Real.log t + P4p) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (PowerSumCurvatureRegion.intF (p - 4) _ _ _ hr).abs
          (PowerSumCurvatureRegion.intF (p - 4) _ _ _ hr) ?_
        intro t ht
        have ht0 : 0 ≤ t := ht.1
        have hlog : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0 ht.2)
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0 _)]
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht0 _)
        have hm := abs_lin_quad_maj P4 P4p (-Real.log t) hP4.le hP4p hlog
        have heq1 : P4 * 0 * Real.log t ^ 2 + (P4 * (-1) + 2 * P4p * 0) * Real.log t +
            (P4 * 0 + P4p * (-1) + 2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
              p * (p - 3) + p * (p - 2) + p * (p - 1)) * 0) = P4 * (-Real.log t) - P4p := by ring
        have heq2 : P4p + P4 ^ 2 / (8 * P4p) * (-Real.log t) ^ 2 =
            P4 ^ 2 / (8 * P4p) * Real.log t ^ 2 + 0 * Real.log t + P4p := by ring
        rw [heq1, ← heq2]; exact hm
      rw [PowerSumCurvatureRegion.integral_poly (p - 4) _ _ _ hr] at hle
      refine hle.trans_eq ?_
      rw [show p - 4 + 1 = p - 3 by ring]
      have hP4p_ne : P4p ≠ 0 := hP4p.ne'
      dsimp only [P4]
      field_simp [hp3.ne', hP4p_ne]
      ring
    have h2' : |((n : ℝ) + 1) ^ 2 * trapezoidal_error (fun t => t ^ p * (0 * Real.log t ^ 2 + -1 * Real.log t + 0)) (n + 1) 0 1 +
        1 / 12 - (3 * p ^ 2 - 6 * p + 2) / (720 * ((n : ℝ) + 1) ^ 2)| ≤
        (∫ t in (0 : ℝ)..1, |t ^ (p - 4) * (P4 * 0 * Real.log t ^ 2 +
          (P4 * (-1) + 2 * P4p * 0) * Real.log t + (P4 * 0 + P4p * (-1) +
          2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
            p * (p - 3) + p * (p - 2) + p * (p - 1)) * 0))|) / (720 * ((n : ℝ) + 1) ^ 2) := by
      convert h2 using 2; ring
    exact h2'.trans (div_le_div_of_nonneg_right hint2 (by positivity))
  · dsimp only at h3
    let P4 := p * (p - 1) * (p - 2) * (p - 3)
    let P4p := (p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
        p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)
    let P4pp := 2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
        p * (p - 3) + p * (p - 2) + p * (p - 1))
    have hint3 : (∫ t in (0 : ℝ)..1, |t ^ (p - 4) * (P4 * 1 * Real.log t ^ 2 +
        (P4 * 0 + 2 * P4p * 1) * Real.log t + (P4 * 0 + P4p * 0 + P4pp * 1))|) ≤
        P4pp / (p - 3) + 2 * (p * (p - 1) * (p - 2)) / (p - 3) ^ 2 := by
      have hle : (∫ t in (0 : ℝ)..1, |t ^ (p - 4) * (P4 * 1 * Real.log t ^ 2 +
          (P4 * 0 + 2 * P4p * 1) * Real.log t + (P4 * 0 + P4p * 0 + P4pp * 1))|) ≤
          ∫ t in (0 : ℝ)..1, t ^ (p - 4) * (P4 * Real.log t ^ 2 + 0 * Real.log t + P4pp) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (PowerSumCurvatureRegion.intF (p - 4) _ _ _ hr).abs
          (PowerSumCurvatureRegion.intF (p - 4) _ _ _ hr) ?_
        intro t ht
        have ht0 : 0 ≤ t := ht.1
        have hlog : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0 ht.2)
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0 _)]
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht0 _)
        have hm := abs_quad_maj P4 P4p P4pp (-Real.log t) hP4.le hP4p.le hP4pp.le hlog
          (prod4_disc_nonneg p hp)
        have heq1 : P4 * 1 * Real.log t ^ 2 + (P4 * 0 + 2 * P4p * 1) * Real.log t +
            (P4 * 0 + P4p * 0 + P4pp * 1) = P4 * (-Real.log t) ^ 2 - 2 * P4p * (-Real.log t) + P4pp := by ring
        have heq2 : P4pp + P4 * (-Real.log t) ^ 2 = P4 * Real.log t ^ 2 + 0 * Real.log t + P4pp := by ring
        rw [heq1, ← heq2]; exact hm
      rw [PowerSumCurvatureRegion.integral_poly (p - 4) _ _ _ hr] at hle
      refine hle.trans_eq ?_
      rw [show p - 4 + 1 = p - 3 by ring]
      dsimp only [P4]
      field_simp [hp3.ne']
      ring
    have h3' : |((n : ℝ) + 1) ^ 2 * trapezoidal_error (fun t => t ^ p * (1 * Real.log t ^ 2 + 0 * Real.log t + 0)) (n + 1) 0 1 +
        (6 * p - 6) / (720 * ((n : ℝ) + 1) ^ 2)| ≤
        (∫ t in (0 : ℝ)..1, |t ^ (p - 4) * (P4 * 1 * Real.log t ^ 2 +
          (P4 * 0 + 2 * P4p * 1) * Real.log t + (P4 * 0 + P4p * 0 + P4pp * 1))|) / (720 * ((n : ℝ) + 1) ^ 2) := by
      convert h3 using 2; ring
    exact h3'.trans (div_le_div_of_nonneg_right hint3 (by positivity))

lemma sum_Icc_1_1 (f : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 1, f k = f 1 := by simp
lemma sum_Icc_1_2 (f : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 2, f k = f 1 + f 2 := by
  rw [Finset.sum_Icc_succ_top (by decide), sum_Icc_1_1]
lemma sum_Icc_1_3 (f : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 3, f k = f 1 + f 2 + f 3 := by
  rw [Finset.sum_Icc_succ_top (by decide), sum_Icc_1_2]
lemma sum_Icc_1_4 (f : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 4, f k = f 1 + f 2 + f 3 + f 4 := by
  rw [Finset.sum_Icc_succ_top (by decide), sum_Icc_1_3]
lemma sum_Icc_1_5 (f : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 5, f k = f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Finset.sum_Icc_succ_top (by decide), sum_Icc_1_4]
lemma sum_Icc_1_6 (f : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 6, f k = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [Finset.sum_Icc_succ_top (by decide), sum_Icc_1_5]
lemma sum_Icc_1_7 (f : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 7, f k = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [Finset.sum_Icc_succ_top (by decide), sum_Icc_1_6]

set_option maxHeartbeats 600000 in
/-- Algebraic criterion certifying positivity of `s^4 * remainderPoly (1/s) t u v w` on a box. -/
lemma regime1A_poly_pos (s t u v w u1 v1 w1 du dv dw sb du_m dv_m dw_m U1_m V1_m W1_m : ℝ)
    (hs0 : 4 ≤ s) (hsb : s ≤ sb) (ht0 : 0 ≤ t) (ht_max : t ≤ 1 / 81)
    (hu_eq : u = (s - 1) / 12 + t * (u1 + du))
    (hv_eq : v = -1 / 12 + t * (v1 + dv))
    (hw_eq : w = t * (w1 + dw))
    (hu1_eq : u1 = -(s - 1) * (s - 2) * (s - 3) / 720)
    (hv1_eq : v1 = (3 * (s - 1) ^ 2 - 6 * (s - 1) + 2) / 720)
    (hw1_eq : w1 = -(6 * (s - 1) - 6) / 720)
    (hdu : |du| ≤ du_m) (hdv : |dv| ≤ dv_m) (hdw : |dw| ≤ dw_m)
    (hU1 : |u1 + du| ≤ U1_m) (hV1 : |v1 + dv| ≤ V1_m) (hW1 : |w1 + dw| ≤ W1_m)
    (hmargin : 0 < 1 / 6 - (1 / 81) * ((8 * sb ^ 2 - 14 * sb + 3) / 180 + 2 * du_m + 4 * sb * dv_m + sb ^ 2 * dw_m) -
      (1 / 81) ^ 2 * (4 * sb ^ 2 * (((sb - 1) / 12) * V1_m + (1 / 12) * U1_m + (1 / 81) * U1_m * V1_m) +
        2 * sb ^ 3 * ((1 / 6) * V1_m + (1 / 81) * V1_m ^ 2) +
        2 * sb * (2 * ((sb - 1) / 12) * U1_m + (1 / 81) * U1_m ^ 2) +
        2 * sb ^ 3 * (((sb - 1) / 12) + (1 / 81) * U1_m) * W1_m + sb ^ 4 * W1_m / 4 +
        sb ^ 4 * (2 * (((sb - 1) / 12) + (1 / 81) * U1_m) * ((1 / 12) + (1 / 81) * V1_m) ^ 2 +
          (((sb - 1) / 12) + (1 / 81) * U1_m) ^ 2 * ((1 / 81) * W1_m)))) :
    0 < (-2 * (1 / s) ^ 4 * u + 4 * (1 / s) ^ 3 * v - (1 / s) ^ 2 * w + (1 / s) ^ 3 / 2 +
      t * (4 * (1 / s) ^ 2 * u * v + 2 * (1 / s) * v ^ 2 - 2 * (1 / s) ^ 3 * u ^ 2 -
        2 * (1 / s) * u * w + w / 4) + t ^ 2 * (2 * u * v ^ 2 - u ^ 2 * w)) := by
  have hs_pos : 0 < s := by linarith
  have hsb_pos : 0 < sb := by linarith
  let U1 := u1 + du; let V1 := v1 + dv; let W1 := w1 + dw
  let u0 := (s - 1) / 12; let v0 := (-1 / 12 : ℝ)
  have hU1_m0 : 0 ≤ U1_m := (abs_nonneg _).trans hU1
  have hV1_m0 : 0 ≤ V1_m := (abs_nonneg _).trans hV1
  have hW1_m0 : 0 ≤ W1_m := (abs_nonneg _).trans hW1
  have hdu_m0 : 0 ≤ du_m := (abs_nonneg _).trans hdu
  have hdv_m0 : 0 ≤ dv_m := (abs_nonneg _).trans hdv
  have hdw_m0 : 0 ≤ dw_m := (abs_nonneg _).trans hdw
  have hid : s ^ 4 * (-2 * (1 / s) ^ 4 * u + 4 * (1 / s) ^ 3 * v - (1 / s) ^ 2 * w + (1 / s) ^ 3 / 2 +
      t * (4 * (1 / s) ^ 2 * u * v + 2 * (1 / s) * v ^ 2 - 2 * (1 / s) ^ 3 * u ^ 2 -
        2 * (1 / s) * u * w + w / 4) + t ^ 2 * (2 * u * v ^ 2 - u ^ 2 * w)) =
      1 / 6 + t * (-(8 * s ^ 2 - 14 * s + 3) / 180 - 2 * du + 4 * s * dv - s ^ 2 * dw) +
      t ^ 2 * (4 * s ^ 2 * (u0 * V1 + v0 * U1 + t * U1 * V1) +
        2 * s ^ 3 * (2 * v0 * V1 + t * V1 ^ 2) -
        2 * s * (2 * u0 * U1 + t * U1 ^ 2) -
        2 * s ^ 3 * u * W1 + s ^ 4 * W1 / 4 +
        s ^ 4 * (2 * u * v ^ 2 - u ^ 2 * w)) := by
    rw [hu_eq, hv_eq, hw_eq, hu1_eq, hv1_eq, hw1_eq]
    dsimp only [U1, V1, W1, u0, v0]
    rw [hu1_eq, hv1_eq, hw1_eq]
    field_simp [hs_pos.ne']
    ring
  have hc1_le : (8 * s ^ 2 - 14 * s + 3) / 180 ≤ (8 * sb ^ 2 - 14 * sb + 3) / 180 := by
    have hdiff : (8 * sb ^ 2 - 14 * sb + 3) - (8 * s ^ 2 - 14 * s + 3) =
        (sb - s) * (8 * (sb + s) - 14) := by ring
    have hnn : 0 ≤ (sb - s) * (8 * (sb + s) - 14) :=
      mul_nonneg (by linarith only [hsb]) (by linarith only [hs0, hsb])
    linarith only [hdiff, hnn]
  have h1_lo : -((8 * sb ^ 2 - 14 * sb + 3) / 180 + 2 * du_m + 4 * sb * dv_m + sb ^ 2 * dw_m) ≤
      -(8 * s ^ 2 - 14 * s + 3) / 180 - 2 * du + 4 * s * dv - s ^ 2 * dw := by
    have hdu1 := (abs_le.mp hdu).2
    have hdv1 := (abs_le.mp hdv).1
    have hdw1 := (abs_le.mp hdw).2
    have h4s : -4 * sb * dv_m ≤ 4 * s * dv := by
      have ha : 4 * s * (-dv_m) ≤ 4 * s * dv := mul_le_mul_of_nonneg_left hdv1 (by linarith only [hs_pos])
      have hb : 4 * s * dv_m ≤ 4 * sb * dv_m := mul_le_mul_of_nonneg_right (by linarith only [hsb]) hdv_m0
      linarith only [ha, hb]
    have hs2w : -(sb ^ 2 * dw_m) ≤ -(s ^ 2 * dw) := by
      have h1 : s ^ 2 * dw ≤ s ^ 2 * dw_m := mul_le_mul_of_nonneg_left hdw1 (sq_nonneg s)
      have hs2 : s ^ 2 ≤ sb ^ 2 := pow_le_pow_left₀ hs_pos.le hsb 2
      have h2 : s ^ 2 * dw_m ≤ sb ^ 2 * dw_m := mul_le_mul_of_nonneg_right hs2 hdw_m0
      linarith only [h1, h2]
    linarith only [hc1_le, hdu1, h4s, hs2w]
  -- Bound the t^2 bracket in absolute value
  have hu0_pos : 0 ≤ u0 := by dsimp only [u0]; linarith only [hs0]
  have hu0_hi : u0 ≤ (sb - 1) / 12 := by dsimp only [u0]; linarith only [hsb]
  have hsb1 : 0 ≤ (sb - 1) / 12 := hu0_pos.trans hu0_hi
  have hu_abs : |u| ≤ (sb - 1) / 12 + (1 / 81) * U1_m := by
    rw [hu_eq]
    calc
      |(s - 1) / 12 + t * (u1 + du)| ≤ |(s - 1) / 12| + |t * (u1 + du)| := abs_add_le _ _
      _ = u0 + t * |U1| := by
        rw [abs_of_nonneg hu0_pos, abs_mul, abs_of_nonneg ht0]
      _ ≤ (sb - 1) / 12 + (1 / 81) * U1_m := by gcongr
  have hv_abs : |v| ≤ 1 / 12 + (1 / 81) * V1_m := by
    rw [hv_eq]
    calc
      |-1 / 12 + t * (v1 + dv)| ≤ |-1 / 12| + |t * (v1 + dv)| := abs_add_le _ _
      _ = 1 / 12 + t * |V1| := by
        rw [show |(-1 / 12 : ℝ)| = 1 / 12 by norm_num, abs_mul, abs_of_nonneg ht0]
      _ ≤ 1 / 12 + (1 / 81) * V1_m := by gcongr
  have hw_abs : |w| ≤ (1 / 81) * W1_m := by
    rw [hw_eq, abs_mul, abs_of_nonneg ht0]; gcongr
  have hq1 : |u0 * V1 + v0 * U1 + t * U1 * V1| ≤
      ((sb - 1) / 12) * V1_m + (1 / 12) * U1_m + (1 / 81) * U1_m * V1_m := by
    calc
      |u0 * V1 + v0 * U1 + t * U1 * V1|
        ≤ |u0 * V1| + |v0 * U1| + |t * U1 * V1| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = u0 * |V1| + (1 / 12) * |U1| + t * |U1| * |V1| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hu0_pos,
            show |v0| = 1 / 12 by dsimp only [v0]; norm_num, abs_of_nonneg ht0]
      _ ≤ ((sb - 1) / 12) * V1_m + (1 / 12) * U1_m + (1 / 81) * U1_m * V1_m := by gcongr
  have hq2 : |2 * v0 * V1 + t * V1 ^ 2| ≤ (1 / 6) * V1_m + (1 / 81) * V1_m ^ 2 := by
    calc
      |2 * v0 * V1 + t * V1 ^ 2| ≤ |2 * v0 * V1| + |t * V1 ^ 2| := abs_add_le _ _
      _ = (1 / 6) * |V1| + t * |V1| ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
            show |v0| = 1 / 12 by dsimp only [v0]; norm_num, abs_of_nonneg ht0, abs_pow]
          ring
      _ ≤ (1 / 6) * V1_m + (1 / 81) * V1_m ^ 2 := by gcongr
  have hq3 : |2 * u0 * U1 + t * U1 ^ 2| ≤ 2 * ((sb - 1) / 12) * U1_m + (1 / 81) * U1_m ^ 2 := by
    calc
      |2 * u0 * U1 + t * U1 ^ 2| ≤ |2 * u0 * U1| + |t * U1 ^ 2| := abs_add_le _ _
      _ = 2 * u0 * |U1| + t * |U1| ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
            abs_of_nonneg hu0_pos, abs_of_nonneg ht0, abs_pow]
      _ ≤ 2 * ((sb - 1) / 12) * U1_m + (1 / 81) * U1_m ^ 2 := by gcongr
  have hq4 : |2 * u * v ^ 2 - u ^ 2 * w| ≤
      2 * (((sb - 1) / 12) + (1 / 81) * U1_m) * ((1 / 12) + (1 / 81) * V1_m) ^ 2 +
        (((sb - 1) / 12) + (1 / 81) * U1_m) ^ 2 * ((1 / 81) * W1_m) := by
    calc
      |2 * u * v ^ 2 - u ^ 2 * w| ≤ |2 * u * v ^ 2| + |u ^ 2 * w| := abs_sub _ _
      _ = 2 * |u| * |v| ^ 2 + |u| ^ 2 * |w| := by
          rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, show |(2 : ℝ)| = 2 by norm_num]
      _ ≤ 2 * (((sb - 1) / 12) + (1 / 81) * U1_m) * ((1 / 12) + (1 / 81) * V1_m) ^ 2 +
            (((sb - 1) / 12) + (1 / 81) * U1_m) ^ 2 * ((1 / 81) * W1_m) := by gcongr
  let Q2 := 4 * s ^ 2 * (u0 * V1 + v0 * U1 + t * U1 * V1) +
      2 * s ^ 3 * (2 * v0 * V1 + t * V1 ^ 2) -
      2 * s * (2 * u0 * U1 + t * U1 ^ 2) -
      2 * s ^ 3 * u * W1 + s ^ 4 * W1 / 4 +
      s ^ 4 * (2 * u * v ^ 2 - u ^ 2 * w)
  let Q2_m := 4 * sb ^ 2 * (((sb - 1) / 12) * V1_m + (1 / 12) * U1_m + (1 / 81) * U1_m * V1_m) +
      2 * sb ^ 3 * ((1 / 6) * V1_m + (1 / 81) * V1_m ^ 2) +
      2 * sb * (2 * ((sb - 1) / 12) * U1_m + (1 / 81) * U1_m ^ 2) +
      2 * sb ^ 3 * (((sb - 1) / 12) + (1 / 81) * U1_m) * W1_m + sb ^ 4 * W1_m / 4 +
      sb ^ 4 * (2 * (((sb - 1) / 12) + (1 / 81) * U1_m) * ((1 / 12) + (1 / 81) * V1_m) ^ 2 +
        (((sb - 1) / 12) + (1 / 81) * U1_m) ^ 2 * ((1 / 81) * W1_m))
  have hQ2_m0 : 0 ≤ Q2_m := by dsimp only [Q2_m]; positivity
  have hQ2_abs : |Q2| ≤ Q2_m := by
    have htri : |Q2| ≤
        |4 * s ^ 2 * (u0 * V1 + v0 * U1 + t * U1 * V1)| +
        |2 * s ^ 3 * (2 * v0 * V1 + t * V1 ^ 2)| +
        |2 * s * (2 * u0 * U1 + t * U1 ^ 2)| +
        |2 * s ^ 3 * u * W1| + |s ^ 4 * W1 / 4| +
        |s ^ 4 * (2 * u * v ^ 2 - u ^ 2 * w)| := by
      dsimp only [Q2]
      calc
        _ ≤ |4 * s ^ 2 * (u0 * V1 + v0 * U1 + t * U1 * V1) + 2 * s ^ 3 * (2 * v0 * V1 + t * V1 ^ 2) -
              2 * s * (2 * u0 * U1 + t * U1 ^ 2) - 2 * s ^ 3 * u * W1 + s ^ 4 * W1 / 4| +
            |s ^ 4 * (2 * u * v ^ 2 - u ^ 2 * w)| := abs_add_le _ _
        _ ≤ |4 * s ^ 2 * (u0 * V1 + v0 * U1 + t * U1 * V1) + 2 * s ^ 3 * (2 * v0 * V1 + t * V1 ^ 2) -
              2 * s * (2 * u0 * U1 + t * U1 ^ 2) - 2 * s ^ 3 * u * W1| + |s ^ 4 * W1 / 4| +
            |s ^ 4 * (2 * u * v ^ 2 - u ^ 2 * w)| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |4 * s ^ 2 * (u0 * V1 + v0 * U1 + t * U1 * V1) + 2 * s ^ 3 * (2 * v0 * V1 + t * V1 ^ 2) -
              2 * s * (2 * u0 * U1 + t * U1 ^ 2)| + |2 * s ^ 3 * u * W1| + |s ^ 4 * W1 / 4| +
            |s ^ 4 * (2 * u * v ^ 2 - u ^ 2 * w)| :=
            add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
        _ ≤ |4 * s ^ 2 * (u0 * V1 + v0 * U1 + t * U1 * V1) + 2 * s ^ 3 * (2 * v0 * V1 + t * V1 ^ 2)| +
            |2 * s * (2 * u0 * U1 + t * U1 ^ 2)| + |2 * s ^ 3 * u * W1| + |s ^ 4 * W1 / 4| +
            |s ^ 4 * (2 * u * v ^ 2 - u ^ 2 * w)| :=
            add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl
        _ ≤ _ :=
            add_le_add (add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl) le_rfl
    refine htri.trans ?_
    dsimp only [Q2_m]
    have ht1 : |4 * s ^ 2 * (u0 * V1 + v0 * U1 + t * U1 * V1)| ≤
        4 * sb ^ 2 * (((sb - 1) / 12) * V1_m + (1 / 12) * U1_m + (1 / 81) * U1_m * V1_m) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
    have ht2 : |2 * s ^ 3 * (2 * v0 * V1 + t * V1 ^ 2)| ≤
        2 * sb ^ 3 * ((1 / 6) * V1_m + (1 / 81) * V1_m ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
    have ht3 : |2 * s * (2 * u0 * U1 + t * U1 ^ 2)| ≤
        2 * sb * (2 * ((sb - 1) / 12) * U1_m + (1 / 81) * U1_m ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
    have ht4 : |2 * s ^ 3 * u * W1| ≤
        2 * sb ^ 3 * (((sb - 1) / 12) + (1 / 81) * U1_m) * W1_m := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]; gcongr
    have ht5 : |s ^ 4 * W1 / 4| ≤ sb ^ 4 * W1_m / 4 := by
      rw [abs_div, abs_mul, abs_of_nonneg (by positivity), show |(4 : ℝ)| = 4 by norm_num]; gcongr
    have ht6 : |s ^ 4 * (2 * u * v ^ 2 - u ^ 2 * w)| ≤
        sb ^ 4 * (2 * (((sb - 1) / 12) + (1 / 81) * U1_m) * ((1 / 12) + (1 / 81) * V1_m) ^ 2 +
          (((sb - 1) / 12) + (1 / 81) * U1_m) ^ 2 * ((1 / 81) * W1_m)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
    linarith only [ht1, ht2, ht3, ht4, ht5, ht6]
  have h1_nonneg : 0 ≤ (8 * sb ^ 2 - 14 * sb + 3) / 180 + 2 * du_m + 4 * sb * dv_m + sb ^ 2 * dw_m := by
    have : 0 ≤ 8 * sb ^ 2 - 14 * sb + 3 := by nlinarith only [hs0, hsb]
    positivity
  have hprod_pos : 0 < s ^ 4 * (-2 * (1 / s) ^ 4 * u + 4 * (1 / s) ^ 3 * v - (1 / s) ^ 2 * w + (1 / s) ^ 3 / 2 +
      t * (4 * (1 / s) ^ 2 * u * v + 2 * (1 / s) * v ^ 2 - 2 * (1 / s) ^ 3 * u ^ 2 -
        2 * (1 / s) * u * w + w / 4) + t ^ 2 * (2 * u * v ^ 2 - u ^ 2 * w)) := by
    rw [hid]
    have hterm1 : -(1 / 81 : ℝ) * ((8 * sb ^ 2 - 14 * sb + 3) / 180 + 2 * du_m + 4 * sb * dv_m + sb ^ 2 * dw_m) ≤
        t * (-(8 * s ^ 2 - 14 * s + 3) / 180 - 2 * du + 4 * s * dv - s ^ 2 * dw) := by
      have ha := mul_le_mul_of_nonneg_left h1_lo ht0
      have hb : -(1 / 81 : ℝ) * ((8 * sb ^ 2 - 14 * sb + 3) / 180 + 2 * du_m + 4 * sb * dv_m + sb ^ 2 * dw_m) ≤
          -t * ((8 * sb ^ 2 - 14 * sb + 3) / 180 + 2 * du_m + 4 * sb * dv_m + sb ^ 2 * dw_m) := by
        nlinarith only [ht_max, h1_nonneg]
      linarith only [ha, hb]
    have hterm2 : -((1 / 81 : ℝ) ^ 2 * Q2_m) ≤ t ^ 2 * Q2 := by
      have ha := mul_le_mul_of_nonneg_left (abs_le.mp hQ2_abs).1 (sq_nonneg t)
      have hb : t ^ 2 ≤ (1 / 81 : ℝ) ^ 2 := pow_le_pow_left₀ ht0 ht_max 2
      have hc := mul_le_mul_of_nonneg_right hb hQ2_m0
      linarith only [ha, hc]
    change 0 < 1 / 6 + t * (-(8 * s ^ 2 - 14 * s + 3) / 180 - 2 * du + 4 * s * dv - s ^ 2 * dw) + t ^ 2 * Q2
    have hmargin' : 0 < 1 / 6 - (1 / 81 : ℝ) * ((8 * sb ^ 2 - 14 * sb + 3) / 180 + 2 * du_m + 4 * sb * dv_m + sb ^ 2 * dw_m) -
        (1 / 81 : ℝ) ^ 2 * Q2_m := hmargin
    linarith only [hmargin', hterm1, hterm2]
  exact pos_of_mul_pos_right hprod_pos (by positivity)

set_option maxHeartbeats 600000 in
lemma regime1A_box (n : ℕ) (hn : 8 ≤ n) (p pa pb : ℝ)
    (hpa : 7 / 2 ≤ pa) (hp_lo : pa ≤ p) (hp_hi : p ≤ pb)
    (du_m dv_m dw_m U1_m V1_m W1_m : ℝ)
    (hdu_b : pb * (pb - 1) * (pb - 2) / 720 ≤ du_m)
    (hdv_b : (((pb - 1) * (pb - 2) * (pb - 3) + pb * (pb - 2) * (pb - 3) +
        pb * (pb - 1) * (pb - 3) + pb * (pb - 1) * (pb - 2)) / (pa - 3) +
      (pb * (pb - 1) * (pb - 2)) ^ 2 / (4 * (pa - 3) *
        ((pa - 1) * (pa - 2) * (pa - 3) + pa * (pa - 2) * (pa - 3) +
          pa * (pa - 1) * (pa - 3) + pa * (pa - 1) * (pa - 2)))) / 720 ≤ dv_m)
    (hdw_b : (2 * ((pb - 2) * (pb - 3) + (pb - 1) * (pb - 3) + (pb - 1) * (pb - 2) +
        pb * (pb - 3) + pb * (pb - 2) + pb * (pb - 1)) / (pa - 3) +
      2 * (pb * (pb - 1) * (pb - 2)) / (pa - 3) ^ 2) / 720 ≤ dw_m)
    (hU1_b : pb * (pb - 1) * (pb - 2) / 720 + du_m ≤ U1_m)
    (hV1_b : (3 * pb ^ 2 - 6 * pb + 2) / 720 + dv_m ≤ V1_m)
    (hW1_b : (6 * pb - 6) / 720 + dw_m ≤ W1_m)
    (hmargin : let sb := pb + 1
      0 < 1 / 6 - (1 / 81) * ((8 * sb ^ 2 - 14 * sb + 3) / 180 + 2 * du_m + 4 * sb * dv_m + sb ^ 2 * dw_m) -
      (1 / 81) ^ 2 * (4 * sb ^ 2 * (((sb - 1) / 12) * V1_m + (1 / 12) * U1_m + (1 / 81) * U1_m * V1_m) +
        2 * sb ^ 3 * ((1 / 6) * V1_m + (1 / 81) * V1_m ^ 2) +
        2 * sb * (2 * ((sb - 1) / 12) * U1_m + (1 / 81) * U1_m ^ 2) +
        2 * sb ^ 3 * (((sb - 1) / 12) + (1 / 81) * U1_m) * W1_m + sb ^ 4 * W1_m / 4 +
        sb ^ 4 * (2 * (((sb - 1) / 12) + (1 / 81) * U1_m) * ((1 / 12) + (1 / 81) * V1_m) ^ 2 +
          (((sb - 1) / 12) + (1 / 81) * U1_m) ^ 2 * ((1 / 81) * W1_m)))) :
    let w := fun k : ℕ => Real.exp (p * (Real.log k - Real.log ((n : ℝ) + 1)))
    let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
    let S := ∑ k ∈ Icc 1 n, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 n, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 n, w k * g k ^ 2) := by
  dsimp only
  have hp : 7 / 2 ≤ p := hpa.trans hp_lo
  have hpb : 7 / 2 ≤ pb := hp.trans hp_hi
  let N : ℝ := (n : ℝ) + 1
  have hN9 : 9 ≤ N := by
    dsimp only [N]
    have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hn8]
  have hN : 0 < N := by linarith only [hN9]
  let t : ℝ := 1 / N ^ 2
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  have ht_max : t ≤ 1 / 81 := by
    dsimp only [t]
    have hN2 : (81 : ℝ) ≤ N ^ 2 := by nlinarith only [hN9]
    exact one_div_le_one_div_of_le (by norm_num) hN2
  let s : ℝ := p + 1
  let F := fun (q a b c r : ℝ) => r ^ q * (a * Real.log r ^ 2 + b * Real.log r + c)
  let eA := fun a b c => N ^ 2 * trapezoidal_error (F p a b c) (n + 1) 0 1
  let u := eA 0 0 1; let v := eA 0 (-1) 0; let w := eA 1 0 0
  let u1 := -p * (p - 1) * (p - 2) / 720
  let v1 := (3 * p ^ 2 - 6 * p + 2) / 720
  let w1 := -(6 * p - 6) / 720
  let du := (u - p / 12) / t - u1
  let dv := (v + 1 / 12) / t - v1
  let dw := w / t - w1
  have htpos : 0 < t := by dsimp only [t]; positivity
  have hm := regime1A_B4_moments n p hp
  dsimp only at hm
  have hP3_mono : p * (p - 1) * (p - 2) ≤ pb * (pb - 1) * (pb - 2) := by
    obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hp_hi
    obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hp
    rw [← sub_nonneg]; ring_nf; positivity
  have hP4p_lo : (pa - 1) * (pa - 2) * (pa - 3) + pa * (pa - 2) * (pa - 3) +
      pa * (pa - 1) * (pa - 3) + pa * (pa - 1) * (pa - 2) ≤
      (p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
      p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2) := by
    obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hp_lo
    obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hpa
    rw [← sub_nonneg]; ring_nf; positivity
  have hP4p_hi : (p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
      p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2) ≤
      (pb - 1) * (pb - 2) * (pb - 3) + pb * (pb - 2) * (pb - 3) +
      pb * (pb - 1) * (pb - 3) + pb * (pb - 1) * (pb - 2) := by
    obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hp_hi
    obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hp
    rw [← sub_nonneg]; ring_nf; positivity
  have hP4pp_hi : 2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
      p * (p - 3) + p * (p - 2) + p * (p - 1)) ≤
      2 * ((pb - 2) * (pb - 3) + (pb - 1) * (pb - 3) + (pb - 1) * (pb - 2) +
      pb * (pb - 3) + pb * (pb - 2) + pb * (pb - 1)) := by
    obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hp_hi
    obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hp
    rw [← sub_nonneg]; ring_nf; positivity
  have hdu : |du| ≤ du_m := by
    have h1 : |u - p / 12 + p * (p - 1) * (p - 2) / (720 * N ^ 2)| = t * |du| := by
      have he : u - p / 12 + p * (p - 1) * (p - 2) / (720 * N ^ 2) = t * du := by
        dsimp only [du, u1, t]; field_simp [hN.ne']; ring
      rw [he, abs_mul, abs_of_pos htpos]
    have h2 : t * |du| ≤ t * (p * (p - 1) * (p - 2) / 720) := by
      rw [← h1]
      refine hm.1.trans_eq ?_
      dsimp only [t, N]; field_simp [hN.ne']
    have h3 : |du| ≤ p * (p - 1) * (p - 2) / 720 := (mul_le_mul_iff_right₀ htpos).mp h2
    exact h3.trans ((div_le_div_of_nonneg_right hP3_mono (by norm_num)).trans hdu_b)
  have hdv : |dv| ≤ dv_m := by
    let P4p := (p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
        p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)
    have h1 : |v + 1 / 12 - (3 * p ^ 2 - 6 * p + 2) / (720 * N ^ 2)| = t * |dv| := by
      have he : v + 1 / 12 - (3 * p ^ 2 - 6 * p + 2) / (720 * N ^ 2) = t * dv := by
        dsimp only [dv, v1, t]; field_simp [hN.ne']
      rw [he, abs_mul, abs_of_pos htpos]
    have h2 : t * |dv| ≤ t * ((P4p / (p - 3) + (p * (p - 1) * (p - 2)) ^ 2 / (4 * (p - 3) * P4p)) / 720) := by
      rw [← h1]
      refine hm.2.1.trans_eq ?_
      dsimp only [t, N, P4p]; field_simp [hN.ne']
    have h3 : |dv| ≤ (P4p / (p - 3) + (p * (p - 1) * (p - 2)) ^ 2 / (4 * (p - 3) * P4p)) / 720 :=
      (mul_le_mul_iff_right₀ htpos).mp h2
    have hpa3 : 0 < pa - 3 := by linarith only [hpa]
    have hp3 : 0 < p - 3 := by linarith only [hp]
    have hP4pa_pos : 0 < (pa - 1) * (pa - 2) * (pa - 3) + pa * (pa - 2) * (pa - 3) +
        pa * (pa - 1) * (pa - 3) + pa * (pa - 1) * (pa - 2) := by
      have h1a : 0 < pa - 2 := by linarith only [hpa]
      have h2a : 0 < pa - 1 := by linarith only [hpa]
      have h3a : 0 < pa := by linarith only [hpa]
      positivity
    have hP4p_pos : 0 < P4p := hP4pa_pos.trans_le hP4p_lo
    have hP3_nn : 0 ≤ p * (p - 1) * (p - 2) := by
      have h1p : 0 ≤ p - 2 := by linarith only [hp]
      have h2p : 0 ≤ p - 1 := by linarith only [hp]
      have h3p : 0 ≤ p := by linarith only [hp]
      positivity
    have h4a : P4p / (p - 3) ≤ ((pb - 1) * (pb - 2) * (pb - 3) + pb * (pb - 2) * (pb - 3) +
        pb * (pb - 1) * (pb - 3) + pb * (pb - 1) * (pb - 2)) / (pa - 3) :=
      div_le_div₀ (by linarith only [hP4p_pos, hP4p_hi]) hP4p_hi hpa3 (by linarith only [hp_lo])
    have h4b : (p * (p - 1) * (p - 2)) ^ 2 / (4 * (p - 3) * P4p) ≤
        (pb * (pb - 1) * (pb - 2)) ^ 2 / (4 * (pa - 3) *
          ((pa - 1) * (pa - 2) * (pa - 3) + pa * (pa - 2) * (pa - 3) +
            pa * (pa - 1) * (pa - 3) + pa * (pa - 1) * (pa - 2))) := by
      apply div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hP3_nn hP3_mono 2) (by positivity)
      have : 4 * (pa - 3) ≤ 4 * (p - 3) := by linarith only [hp_lo]
      exact mul_le_mul this hP4p_lo hP4pa_pos.le (by positivity)
    have h4 : (P4p / (p - 3) + (p * (p - 1) * (p - 2)) ^ 2 / (4 * (p - 3) * P4p)) / 720 ≤
        (((pb - 1) * (pb - 2) * (pb - 3) + pb * (pb - 2) * (pb - 3) +
          pb * (pb - 1) * (pb - 3) + pb * (pb - 1) * (pb - 2)) / (pa - 3) +
        (pb * (pb - 1) * (pb - 2)) ^ 2 / (4 * (pa - 3) *
          ((pa - 1) * (pa - 2) * (pa - 3) + pa * (pa - 2) * (pa - 3) +
            pa * (pa - 1) * (pa - 3) + pa * (pa - 1) * (pa - 2)))) / 720 := by
      linarith only [h4a, h4b]
    exact h3.trans (h4.trans hdv_b)
  have hdw : |dw| ≤ dw_m := by
    let P4pp := 2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
        p * (p - 3) + p * (p - 2) + p * (p - 1))
    have h1 : |w + (6 * p - 6) / (720 * N ^ 2)| = t * |dw| := by
      have he : w + (6 * p - 6) / (720 * N ^ 2) = t * dw := by
        dsimp only [dw, w1, t]; field_simp [hN.ne']; ring
      rw [he, abs_mul, abs_of_pos htpos]
    have h2 : t * |dw| ≤ t * ((P4pp / (p - 3) + 2 * (p * (p - 1) * (p - 2)) / (p - 3) ^ 2) / 720) := by
      rw [← h1]
      refine hm.2.2.trans_eq ?_
      dsimp only [t, N, P4pp]; field_simp [hN.ne']
    have h3 : |dw| ≤ (P4pp / (p - 3) + 2 * (p * (p - 1) * (p - 2)) / (p - 3) ^ 2) / 720 :=
      (mul_le_mul_iff_right₀ htpos).mp h2
    have hpa3 : 0 < pa - 3 := by linarith only [hpa]
    have h4a : P4pp / (p - 3) ≤ 2 * ((pb - 2) * (pb - 3) + (pb - 1) * (pb - 3) + (pb - 1) * (pb - 2) +
        pb * (pb - 3) + pb * (pb - 2) + pb * (pb - 1)) / (pa - 3) := by
      apply div_le_div₀ _ hP4pp_hi hpa3 (by linarith only [hp_lo])
      have h1b : 0 ≤ pb - 3 := by linarith only [hpb]
      have h2b : 0 ≤ pb - 2 := by linarith only [hpb]
      have h3b : 0 ≤ pb - 1 := by linarith only [hpb]
      have h4b' : 0 ≤ pb := by linarith only [hpb]
      positivity
    have h4b : 2 * (p * (p - 1) * (p - 2)) / (p - 3) ^ 2 ≤
        2 * (pb * (pb - 1) * (pb - 2)) / (pa - 3) ^ 2 := by
      apply div_le_div₀ _ (by linarith only [hP3_mono]) (sq_pos_of_pos hpa3)
        (pow_le_pow_left₀ hpa3.le (by linarith only [hp_lo]) 2)
      have h2b : 0 ≤ pb - 2 := by linarith only [hpb]
      have h3b : 0 ≤ pb - 1 := by linarith only [hpb]
      have h4b' : 0 ≤ pb := by linarith only [hpb]
      positivity
    have h4 : (P4pp / (p - 3) + 2 * (p * (p - 1) * (p - 2)) / (p - 3) ^ 2) / 720 ≤
        (2 * ((pb - 2) * (pb - 3) + (pb - 1) * (pb - 3) + (pb - 1) * (pb - 2) +
          pb * (pb - 3) + pb * (pb - 2) + pb * (pb - 1)) / (pa - 3) +
        2 * (pb * (pb - 1) * (pb - 2)) / (pa - 3) ^ 2) / 720 := by
      linarith only [h4a, h4b]
    exact h3.trans (h4.trans hdw_b)
  have hU1 : |u1 + du| ≤ U1_m := by
    have hu1_abs : |u1| ≤ pb * (pb - 1) * (pb - 2) / 720 := by
      dsimp only [u1]
      have hpos : 0 ≤ p * (p - 1) * (p - 2) / 720 := by
        have h1p : 0 ≤ p - 2 := by linarith only [hp]
        have h2p : 0 ≤ p - 1 := by linarith only [hp]
        have h3p : 0 ≤ p := by linarith only [hp]
        positivity
      rw [show -p * (p - 1) * (p - 2) / 720 = -(p * (p - 1) * (p - 2) / 720) by ring,
        abs_neg, abs_of_nonneg hpos]
      exact div_le_div_of_nonneg_right hP3_mono (by norm_num)
    exact (abs_add_le u1 du).trans ((add_le_add hu1_abs hdu).trans hU1_b)
  have hV1 : |v1 + dv| ≤ V1_m := by
    have hv1_abs : |v1| ≤ (3 * pb ^ 2 - 6 * pb + 2) / 720 := by
      dsimp only [v1]
      have hpos : 0 ≤ (3 * p ^ 2 - 6 * p + 2) / 720 := by nlinarith only [hp]
      rw [abs_of_nonneg hpos]
      have hinc : 3 * p ^ 2 - 6 * p + 2 ≤ 3 * pb ^ 2 - 6 * pb + 2 := by
        have : 0 ≤ (pb - p) * (3 * (pb + p) - 6) := mul_nonneg (by linarith only [hp_hi]) (by linarith only [hp, hpb])
        linarith only [this]
      linarith only [hinc]
    exact (abs_add_le v1 dv).trans ((add_le_add hv1_abs hdv).trans hV1_b)
  have hW1 : |w1 + dw| ≤ W1_m := by
    have hw1_abs : |w1| ≤ (6 * pb - 6) / 720 := by
      dsimp only [w1]
      rw [show -(6 * p - 6) / 720 = -((6 * p - 6) / 720) by ring,
        abs_neg, abs_of_nonneg (by linarith only [hp])]
      linarith only [hp_hi]
    exact (abs_add_le w1 dw).trans ((add_le_add hw1_abs hdw).trans hW1_b)
  have hrem_pos := regime1A_poly_pos s t u v w u1 v1 w1 du dv dw (pb + 1) du_m dv_m dw_m U1_m V1_m W1_m
    (by dsimp only [s]; linarith only [hp]) (by dsimp only [s]; linarith only [hp_hi]) ht0 ht_max
    (by dsimp only [s, du, u1]; field_simp [htpos.ne']; ring)
    (by dsimp only [dv, v1]; field_simp [htpos.ne']; ring)
    (by dsimp only [dw, w1]; field_simp [htpos.ne']; ring)
    (by dsimp only [s, u1]; ring) (by dsimp only [s, v1]; ring) (by dsimp only [s, w1]; ring)
    hdu hdv hdw hU1 hV1 hW1 hmargin
  let S := ∑ k ∈ Finset.Icc 1 n, Real.exp (p * (Real.log k - Real.log ((n : ℝ) + 1)))
  let V := ∑ k ∈ Finset.Icc 1 n, Real.exp (p * (Real.log k - Real.log ((n : ℝ) + 1))) *
      (Real.log ((n : ℝ) + 1) - Real.log k)
  let W := ∑ k ∈ Finset.Icc 1 n, Real.exp (p * (Real.log k - Real.log ((n : ℝ) + 1))) *
      (Real.log ((n : ℝ) + 1) - Real.log k) ^ 2
  have hS : 0 < S := PowerSumTail.gap_sum_pos n (by omega) p
  have H := fun A B C => PowerSumCurvatureRegion.integral_poly p A B C (by linarith only [hp])
  have hA : (1 / s) + (1 / N ^ 2) * u = (S + 1 / 2) / N := by
    have h := PowerSumCurvatureRegion.reconstruct n p 0 0 1 (1 / s) (by linarith only [hp]) (by simpa [s] using H 0 0 1)
    dsimp only at h
    have hraw : (∑ k ∈ Finset.Icc 1 n, Real.exp (p * (Real.log k - Real.log ((n : ℝ) + 1))) *
        (0 * (Real.log ((n : ℝ) + 1) - Real.log k) ^ 2 - 0 * (Real.log ((n : ℝ) + 1) - Real.log k) + 1)) = S := by
      dsimp only [S]; apply sum_congr rfl; intro k _; ring
    rw [hraw] at h
    convert h using 1; ring
  have hB : (1 / s) ^ 2 + (1 / N ^ 2) * v = V / N := by
    have h := PowerSumCurvatureRegion.reconstruct n p 0 (-1) 0 ((1 / s) ^ 2) (by linarith only [hp])
      (by simpa [s, div_pow, div_eq_mul_inv] using H 0 (-1) 0)
    dsimp only at h
    have hraw : (∑ k ∈ Finset.Icc 1 n, Real.exp (p * (Real.log k - Real.log ((n : ℝ) + 1))) *
        (0 * (Real.log ((n : ℝ) + 1) - Real.log k) ^ 2 - (-1) * (Real.log ((n : ℝ) + 1) - Real.log k) + 0)) = V := by
      dsimp only [V]; apply sum_congr rfl; intro k _; ring
    rw [hraw] at h
    convert h using 1; ring
  have hC : 2 * (1 / s) ^ 3 + (1 / N ^ 2) * w = W / N := by
    have h := PowerSumCurvatureRegion.reconstruct n p 1 0 0 (2 * (1 / s) ^ 3) (by linarith only [hp])
      (by simpa [s, div_pow, div_eq_mul_inv] using H 1 0 0)
    dsimp only at h
    have hraw : (∑ k ∈ Finset.Icc 1 n, Real.exp (p * (Real.log k - Real.log ((n : ℝ) + 1))) *
        (1 * (Real.log ((n : ℝ) + 1) - Real.log k) ^ 2 - 0 * (Real.log ((n : ℝ) + 1) - Real.log k) + 0)) = W := by
      dsimp only [W]; apply sum_congr rfl; intro k _; ring
    rw [hraw] at h
    convert h using 1; ring
  have hsc := PowerSumCurvatureRegion.scaled_formula N S V W (1 / s) u v w hN hS hA hB hC
  have hden : ((1 / s + (1 / N ^ 2) * u) ^ 2 - (1 / N ^ 2) / 4) = S * (S + 1) / N ^ 2 := by
    rw [hA]; field_simp [hN.ne']; ring
  have hden_pos : 0 < ((1 / s + (1 / N ^ 2) * u) ^ 2 - (1 / N ^ 2) / 4) ^ 2 := by
    rw [hden]; positivity
  have hquot_pos : 0 < N ^ 3 * (((1 + 2 * S) * V ^ 2 - S * (1 + S) * W) / (S ^ 2 * (S + 1) ^ 2)) := by
    rw [hsc]; exact div_pos hrem_pos hden_pos
  have hnum_pos : 0 < ((1 + 2 * S) * V ^ 2 - S * (1 + S) * W) / (S ^ 2 * (S + 1) ^ 2) :=
    pos_of_mul_pos_right hquot_pos (by positivity)
  have hfinal : 0 < (1 + 2 * S) * V ^ 2 - S * (1 + S) * W :=
    (div_pos_iff_of_pos_right (by positivity)).mp hnum_pos
  exact hfinal.le


lemma regime1A_all (n : ℕ) (hn : 8 ≤ n) (p : ℝ) (hp1 : 7 / 2 ≤ p) (hp2 : p ≤ 9 / 2) :
    let w := fun k : ℕ => Real.exp (p * (Real.log k - Real.log ((n : ℝ) + 1)))
    let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
    let S := ∑ k ∈ Icc 1 n, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 n, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 n, w k * g k ^ 2) := by
  by_cases h1 : p ≤ 15 / 4

  ·
    exact regime1A_box n hn p (7 / 2 : ℝ) (15 / 4 : ℝ) (by norm_num) (by linarith) (by linarith) (13 / 500 : ℝ) (53 / 500 : ℝ) (89 / 250 : ℝ) (13 / 250 : ℝ) (137 / 1000 : ℝ) (379 / 1000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · by_cases h2 : p ≤ 4
    ·
      exact regime1A_box n hn p (15 / 4 : ℝ) (4 : ℝ) (by norm_num) (by linarith) (by linarith) (17 / 500 : ℝ) (101 / 1000 : ℝ) (249 / 1000 : ℝ) (17 / 250 : ℝ) (69 / 500 : ℝ) (137 / 500 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · by_cases h3 : p ≤ 17 / 4
      ·
        exact regime1A_box n hn p (4 : ℝ) (17 / 4 : ℝ) (by norm_num) (by linarith) (by linarith) (11 / 250 : ℝ) (13 / 125 : ℝ) (103 / 500 : ℝ) (11 / 125 : ℝ) (147 / 1000 : ℝ) (117 / 500 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ·
        exact regime1A_box n hn p (17 / 4 : ℝ) (9 / 2 : ℝ) (by norm_num) (by linarith) (by linarith) (11 / 200 : ℝ) (11 / 100 : ℝ) (37 / 200 : ℝ) (11 / 100 : ℝ) (4 / 25 : ℝ) (43 / 200 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Helper to lift a single term `exp(x*(log k - log N))` into polynomial Taylor bounds around `x = 4`. -/
lemma term_taylor_pos_delta (k N : ℕ) (hk : 0 < k) (hN : 0 < N) (y glo ghi : ℝ)
    (hy0 : 0 ≤ y) (hglo0 : 0 ≤ glo)
    (hglo : glo ≤ Real.log (N : ℝ) - Real.log (k : ℝ))
    (hghi : Real.log (N : ℝ) - Real.log (k : ℝ) ≤ ghi) :
    let w := Real.exp ((4 + y) * (Real.log (k : ℝ) - Real.log (N : ℝ)))
    let c := ((k : ℝ) / (N : ℝ)) ^ 4
    let w_lo := c * (1 - y * ghi + y ^ 2 * glo ^ 2 / 2 - y ^ 3 * ghi ^ 3 / 6)
    let w_hi := c * (1 - y * glo + y ^ 2 * ghi ^ 2 / 2 - y ^ 3 * glo ^ 3 / 6 + y ^ 4 * ghi ^ 4 / 24)
    w_lo ≤ w ∧ w ≤ w_hi ∧ w_lo * glo ≤ w * (Real.log (N : ℝ) - Real.log (k : ℝ)) ∧
    w * (Real.log (N : ℝ) - Real.log (k : ℝ)) ^ 2 ≤ w_hi * ghi ^ 2 := by
  dsimp only
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  let g := Real.log (N : ℝ) - Real.log (k : ℝ)
  have hg0 : 0 ≤ g := hglo0.trans hglo
  have hghi0 : 0 ≤ ghi := hg0.trans hghi
  have hw_eq : Real.exp ((4 + y) * (Real.log (k : ℝ) - Real.log (N : ℝ))) =
      ((k : ℝ) / (N : ℝ)) ^ 4 * Real.exp (-y * g) := by
    have h4 : ((k : ℝ) / (N : ℝ)) ^ 4 = Real.exp (4 * (Real.log (k : ℝ) - Real.log (N : ℝ))) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hk0 hN0),
        Real.log_div hk0.ne' hN0.ne']
      congr 1; push_cast; ring
    rw [h4, ← Real.exp_add]
    congr 1; dsimp only [g]; ring
  have hc0 : 0 ≤ ((k : ℝ) / (N : ℝ)) ^ 4 := by positivity
  have ht := exp_taylor3_neg (-y * g) (by nlinarith)
  have hlo : ((k : ℝ) / (N : ℝ)) ^ 4 * (1 - y * ghi + y ^ 2 * glo ^ 2 / 2 - y ^ 3 * ghi ^ 3 / 6) ≤
      Real.exp ((4 + y) * (Real.log (k : ℝ) - Real.log (N : ℝ))) := by
    rw [hw_eq]
    apply mul_le_mul_of_nonneg_left _ hc0
    have h1 : 1 - y * ghi + y ^ 2 * glo ^ 2 / 2 - y ^ 3 * ghi ^ 3 / 6 ≤
        1 + (-y * g) + (-y * g) ^ 2 / 2 + (-y * g) ^ 3 / 6 := by
      have ha : y * g ≤ y * ghi := by gcongr
      have hb : y ^ 2 * glo ^ 2 ≤ y ^ 2 * g ^ 2 := by gcongr
      have hc : y ^ 3 * g ^ 3 ≤ y ^ 3 * ghi ^ 3 := by gcongr
      nlinarith
    exact h1.trans ht.1
  have hhi : Real.exp ((4 + y) * (Real.log (k : ℝ) - Real.log (N : ℝ))) ≤
      ((k : ℝ) / (N : ℝ)) ^ 4 * (1 - y * glo + y ^ 2 * ghi ^ 2 / 2 - y ^ 3 * glo ^ 3 / 6 + y ^ 4 * ghi ^ 4 / 24) := by
    rw [hw_eq]
    apply mul_le_mul_of_nonneg_left _ hc0
    have h1 : 1 + (-y * g) + (-y * g) ^ 2 / 2 + (-y * g) ^ 3 / 6 + (-y * g) ^ 4 / 24 ≤
        1 - y * glo + y ^ 2 * ghi ^ 2 / 2 - y ^ 3 * glo ^ 3 / 6 + y ^ 4 * ghi ^ 4 / 24 := by
      have ha : y * glo ≤ y * g := by gcongr
      have hb : y ^ 2 * g ^ 2 ≤ y ^ 2 * ghi ^ 2 := by gcongr
      have hc : y ^ 3 * glo ^ 3 ≤ y ^ 3 * g ^ 3 := by gcongr
      have hd : y ^ 4 * g ^ 4 ≤ y ^ 4 * ghi ^ 4 := by gcongr
      nlinarith
    exact ht.2.trans h1
  refine ⟨hlo, hhi, ?_, ?_⟩
  · calc
      _ ≤ Real.exp ((4 + y) * (Real.log (k : ℝ) - Real.log (N : ℝ))) * glo :=
        mul_le_mul_of_nonneg_right hlo hglo0
      _ ≤ Real.exp ((4 + y) * (Real.log (k : ℝ) - Real.log (N : ℝ))) * g :=
        mul_le_mul_of_nonneg_left hglo (Real.exp_nonneg _)
  · calc
      Real.exp ((4 + y) * (Real.log (k : ℝ) - Real.log (N : ℝ))) * g ^ 2
        ≤ Real.exp ((4 + y) * (Real.log (k : ℝ) - Real.log (N : ℝ))) * ghi ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg0 hghi 2) (Real.exp_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hhi (sq_nonneg ghi)

lemma term_taylor_neg_delta (k N : ℕ) (hk : 0 < k) (hN : 0 < N) (y glo ghi r : ℝ)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) (hglo0 : 0 ≤ glo)
    (hglo : glo ≤ Real.log (N : ℝ) - Real.log (k : ℝ))
    (hghi : Real.log (N : ℝ) - Real.log (k : ℝ) ≤ ghi)
    (hr0 : 0 ≤ r) (hr : (N : ℝ) / (k : ℝ) ≤ r ^ 2) :
    let w := Real.exp ((4 - y) * (Real.log (k : ℝ) - Real.log (N : ℝ)))
    let c := ((k : ℝ) / (N : ℝ)) ^ 4
    let w_lo := c * (1 + y * glo + y ^ 2 * glo ^ 2 / 2 + y ^ 3 * glo ^ 3 / 6)
    let w_hi := c * (1 + y * ghi + y ^ 2 * ghi ^ 2 / 2 + y ^ 3 * ghi ^ 3 / 6 + r * y ^ 4 * ghi ^ 4 / 24)
    w_lo ≤ w ∧ w ≤ w_hi ∧ w_lo * glo ≤ w * (Real.log (N : ℝ) - Real.log (k : ℝ)) ∧
    w * (Real.log (N : ℝ) - Real.log (k : ℝ)) ^ 2 ≤ w_hi * ghi ^ 2 := by
  dsimp only
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  let g := Real.log (N : ℝ) - Real.log (k : ℝ)
  have hg0 : 0 ≤ g := hglo0.trans hglo
  have hghi0 : 0 ≤ ghi := hg0.trans hghi
  have hw_eq : Real.exp ((4 - y) * (Real.log (k : ℝ) - Real.log (N : ℝ))) =
      ((k : ℝ) / (N : ℝ)) ^ 4 * Real.exp (y * g) := by
    have h4 : ((k : ℝ) / (N : ℝ)) ^ 4 = Real.exp (4 * (Real.log (k : ℝ) - Real.log (N : ℝ))) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hk0 hN0),
        Real.log_div hk0.ne' hN0.ne']
      congr 1; push_cast; ring
    rw [h4, ← Real.exp_add]
    congr 1; dsimp only [g]; ring
  have hc0 : 0 ≤ ((k : ℝ) / (N : ℝ)) ^ 4 := by positivity
  have hexp_half : Real.exp (g / 2) ≤ r := by
    have hsq : Real.exp (g / 2) ^ 2 ≤ r ^ 2 := by
      rw [sq, ← Real.exp_add, show g / 2 + g / 2 = Real.log ((N : ℝ) / (k : ℝ)) by
        dsimp only [g]; rw [Real.log_div hN0.ne' hk0.ne']; ring, Real.exp_log (div_pos hN0 hk0)]
      exact hr
    nlinarith [Real.exp_pos (g / 2)]
  have ht := exp_taylor3_pos (y * g) (g / 2) (mul_nonneg hy0 hg0) (by nlinarith)
  have hlo : ((k : ℝ) / (N : ℝ)) ^ 4 * (1 + y * glo + y ^ 2 * glo ^ 2 / 2 + y ^ 3 * glo ^ 3 / 6) ≤
      Real.exp ((4 - y) * (Real.log (k : ℝ) - Real.log (N : ℝ))) := by
    rw [hw_eq]
    apply mul_le_mul_of_nonneg_left _ hc0
    have h1 : 1 + y * glo + y ^ 2 * glo ^ 2 / 2 + y ^ 3 * glo ^ 3 / 6 ≤
        1 + y * g + (y * g) ^ 2 / 2 + (y * g) ^ 3 / 6 := by
      have ha : y * glo ≤ y * g := by gcongr
      have hb : y ^ 2 * glo ^ 2 ≤ y ^ 2 * g ^ 2 := by gcongr
      have hc : y ^ 3 * glo ^ 3 ≤ y ^ 3 * g ^ 3 := by gcongr
      nlinarith
    exact h1.trans ht.1
  have hhi : Real.exp ((4 - y) * (Real.log (k : ℝ) - Real.log (N : ℝ))) ≤
      ((k : ℝ) / (N : ℝ)) ^ 4 * (1 + y * ghi + y ^ 2 * ghi ^ 2 / 2 + y ^ 3 * ghi ^ 3 / 6 + r * y ^ 4 * ghi ^ 4 / 24) := by
    rw [hw_eq]
    apply mul_le_mul_of_nonneg_left _ hc0
    have h1 : 1 + y * g + (y * g) ^ 2 / 2 + (y * g) ^ 3 / 6 + Real.exp (g / 2) * (y * g) ^ 4 / 24 ≤
        1 + y * ghi + y ^ 2 * ghi ^ 2 / 2 + y ^ 3 * ghi ^ 3 / 6 + r * y ^ 4 * ghi ^ 4 / 24 := by
      have ha : y * g ≤ y * ghi := by gcongr
      have hb : y ^ 2 * g ^ 2 ≤ y ^ 2 * ghi ^ 2 := by gcongr
      have hc : y ^ 3 * g ^ 3 ≤ y ^ 3 * ghi ^ 3 := by gcongr
      have hd : Real.exp (g / 2) * (y * g) ^ 4 ≤ r * (y * ghi) ^ 4 := by
        have h4 : (y * g) ^ 4 ≤ (y * ghi) ^ 4 := pow_le_pow_left₀ (mul_nonneg hy0 hg0) ha 4
        exact mul_le_mul hexp_half h4 (by positivity) hr0
      nlinarith
    exact ht.2.trans h1
  refine ⟨hlo, hhi, ?_, ?_⟩
  · calc
      _ ≤ Real.exp ((4 - y) * (Real.log (k : ℝ) - Real.log (N : ℝ))) * glo :=
        mul_le_mul_of_nonneg_right hlo hglo0
      _ ≤ Real.exp ((4 - y) * (Real.log (k : ℝ) - Real.log (N : ℝ))) * g :=
        mul_le_mul_of_nonneg_left hglo (Real.exp_nonneg _)
  · calc
      Real.exp ((4 - y) * (Real.log (k : ℝ) - Real.log (N : ℝ))) * g ^ 2
        ≤ Real.exp ((4 - y) * (Real.log (k : ℝ) - Real.log (N : ℝ))) * ghi ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg0 hghi 2) (Real.exp_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hhi (sq_nonneg ghi)

lemma moment_combine_bounds (S M1 M2 Slo Shi M1lo M2hi : ℝ)
    (hS0 : 0 ≤ S) (_hM10 : 0 ≤ M1) (hM20 : 0 ≤ M2) (hM1lo0 : 0 ≤ M1lo)
    (hSlo : Slo ≤ S) (hShi : S ≤ Shi) (hM1lo : M1lo ≤ M1) (hM2hi : M2 ≤ M2hi)
    (hcert : 0 ≤ (1 + 2 * Slo) * M1lo ^ 2 - Shi * (1 + Shi) * M2hi) :
    0 ≤ (1 + 2 * S) * M1 ^ 2 - S * (1 + S) * M2 := by
  have h1 : (1 + 2 * Slo) * M1lo ^ 2 ≤ (1 + 2 * S) * M1 ^ 2 := by
    have hM : M1lo ^ 2 ≤ M1 ^ 2 := pow_le_pow_left₀ hM1lo0 hM1lo 2
    have hA : 1 + 2 * Slo ≤ 1 + 2 * S := by linarith
    have hS1 : 0 ≤ 1 + 2 * S := by linarith
    nlinarith [sq_nonneg M1lo, sq_nonneg M1]
  have h2 : S * (1 + S) * M2 ≤ Shi * (1 + Shi) * M2hi := by
    have hShi0 : 0 ≤ Shi := hS0.trans hShi
    have hSS : S * (1 + S) ≤ Shi * (1 + Shi) := by nlinarith
    exact mul_le_mul hSS hM2hi hM20 (by positivity)
  linarith


set_option maxHeartbeats 800000 in
lemma regime1B_n4_pos (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    let x := 4 + y
    let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log ((4 : ℝ) + 1)))
    let g := fun k : ℕ => Real.log ((4 : ℝ) + 1) - Real.log k
    let S := ∑ k ∈ Icc 1 4, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 4, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 4, w k * g k ^ 2) := by
  dsimp only
  rw [show ((4 : ℝ) + 1) = (5 : ℝ) by norm_num]
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have h5 := log_five_bounds
  have h7 := log_seven_bounds
  have hl1 : Real.log (1 : ℝ) = 0 := Real.log_one
  have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hl6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hl8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring

  have ht1 := term_taylor_pos_delta 1 5 (by norm_num) (by norm_num) y (80471 / 50000 : ℝ) (32189 / 20000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have ht2 := term_taylor_pos_delta 2 5 (by norm_num) (by norm_num) y (91627 / 100000 : ℝ) (91631 / 100000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have ht3 := term_taylor_pos_delta 3 5 (by norm_num) (by norm_num) y (1277 / 2500 : ℝ) (10217 / 20000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have ht4 := term_taylor_pos_delta 4 5 (by norm_num) (by norm_num) y (2789 / 12500 : ℝ) (22317 / 100000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hM1_nn : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 4, Real.exp ((4 + y) * (Real.log (k : ℝ) - Real.log (5 : ℝ))) *
      (Real.log (5 : ℝ) - Real.log (k : ℝ)) := by
    apply sum_nonneg
    intro k hk
    have hk1 : 0 < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkn : (k : ℝ) ≤ (5 : ℝ) := by exact_mod_cast (show k ≤ 5 by have := (Finset.mem_Icc.mp hk).2; omega)
    exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (Real.log_le_log hk1 hkn))
  rw [sum_Icc_1_4, sum_Icc_1_4, sum_Icc_1_4]
  rw [sum_Icc_1_4] at hM1_nn
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at hM1_nn ⊢
  refine moment_combine_bounds _ _ _ ((354 / 625 : ℝ) + (-5739039 / 31250000 : ℝ) * y + (124754051973 / 3125000000000 : ℝ) * y ^ 2 + (-5020445096031089 / 625000000000000000 : ℝ) * y ^ 3) ((354 / 625 : ℝ) + (-5738163 / 31250000 : ℝ) * y + (49912740401 / 1250000000000 : ℝ) * y ^ 2 + (-1254822621579791 / 156250000000000000 : ℝ) * y ^ 3 + (1207037595922294587481 / 750000000000000000000000 : ℝ) * y ^ 4) ((5738163 / 31250000 : ℝ) + (-249535900803 / 3125000000000 : ℝ) * y + (3764467864739373 / 156250000000000000 : ℝ) * y ^ 2 + (-402324204366135856833 / 62500000000000000000000 : ℝ) * y ^ 3) ((49912740401 / 625000000000 : ℝ) + (-3012036108559511 / 62500000000000000 : ℝ) * y + (1207037595922294587481 / 62500000000000000000000 : ℝ) * y ^ 2 + (-6022879871730957285348329 / 937500000000000000000000000 : ℝ) * y ^ 3 + (2832238099536325802649727876601 / 1500000000000000000000000000000000 : ℝ) * y ^ 4)
    (by positivity) hM1_nn (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · let u : ℝ := 2 * y
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have heq : (5738163 / 31250000 : ℝ) + (-249535900803 / 3125000000000 : ℝ) * y + (3764467864739373 / 156250000000000000 : ℝ) * y ^ 2 + (-402324204366135856833 / 62500000000000000000000 : ℝ) * y ^ 3 = (5738163 / 31250000 : ℝ) * (1 - u) ^ 3 + (3193361899197 / 6250000000000 : ℝ) * u ^ 1 * (1 - u) ^ 2 + (298147067704139373 / 625000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 1 + (74456986023185362543167 / 500000000000000000000000 : ℝ) * u ^ 3 := by dsimp only [u]; ring
    rw [heq]; positivity
  · dsimp only at ht1 ht2 ht3 ht4; linarith only [ht1.1, ht2.1, ht3.1, ht4.1]
  · dsimp only at ht1 ht2 ht3 ht4; linarith only [ht1.2.1, ht2.2.1, ht3.2.1, ht4.2.1]
  · dsimp only at ht1 ht2 ht3 ht4; linarith only [ht1.2.2.1, ht2.2.2.1, ht3.2.2.1, ht4.2.2.1]
  · dsimp only at ht1 ht2 ht3 ht4; linarith only [ht1.2.2.2, ht2.2.2.2, ht3.2.2.2, ht4.2.2.2]
  · let u : ℝ := 2 * y
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have heq : (1 + 2 * ((354 / 625 : ℝ) + (-5739039 / 31250000 : ℝ) * y + (124754051973 / 3125000000000 : ℝ) * y ^ 2 + (-5020445096031089 / 625000000000000000 : ℝ) * y ^ 3)) * ((5738163 / 31250000 : ℝ) + (-249535900803 / 3125000000000 : ℝ) * y + (3764467864739373 / 156250000000000000 : ℝ) * y ^ 2 + (-402324204366135856833 / 62500000000000000000000 : ℝ) * y ^ 3) ^ 2 -
        ((354 / 625 : ℝ) + (-5738163 / 31250000 : ℝ) * y + (49912740401 / 1250000000000 : ℝ) * y ^ 2 + (-1254822621579791 / 156250000000000000 : ℝ) * y ^ 3 + (1207037595922294587481 / 750000000000000000000000 : ℝ) * y ^ 4) * (1 + ((354 / 625 : ℝ) + (-5738163 / 31250000 : ℝ) * y + (49912740401 / 1250000000000 : ℝ) * y ^ 2 + (-1254822621579791 / 156250000000000000 : ℝ) * y ^ 3 + (1207037595922294587481 / 750000000000000000000000 : ℝ) * y ^ 4)) * ((49912740401 / 625000000000 : ℝ) + (-3012036108559511 / 62500000000000000 : ℝ) * y + (1207037595922294587481 / 62500000000000000000000 : ℝ) * y ^ 2 + (-6022879871730957285348329 / 937500000000000000000000000 : ℝ) * y ^ 3 + (2832238099536325802649727876601 / 1500000000000000000000000000000000 : ℝ) * y ^ 4) =
        (322948503344031 / 305175781250000000 : ℝ) * (1 - u) ^ 12 + (747739793647345663311 / 61035156250000000000000 : ℝ) * u ^ 1 * (1 - u) ^ 11 + (793759711008088744435014161 / 12207031250000000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 10 + (255411344011742460769799620422711 / 1220703125000000000000000000000000 : ℝ) * u ^ 3 * (1 - u) ^ 9 + (1065198233476591635969047817240307606847 / 2343750000000000000000000000000000000000 : ℝ) * u ^ 4 * (1 - u) ^ 8 + (1644816960909314848342601900577731697126024193 / 2343750000000000000000000000000000000000000000 : ℝ) * u ^ 5 * (1 - u) ^ 7 + (740106438824423706061521299210534615488228586149387 / 937500000000000000000000000000000000000000000000000 : ℝ) * u ^ 6 * (1 - u) ^ 6 + (183186238255551565347243310147145795743365729776851622497 / 281250000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 7 * (1 - u) ^ 5 + (351684099165091002105431469145542531804464160066148470873881257 / 900000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 8 * (1 - u) ^ 4 + (14943061120332661960552358759545205256875517514089886228318987854529 / 90000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 9 * (1 - u) ^ 3 + (1704578173394874129398696977140241697756244211109485969787876689033966789 / 36000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 10 * (1 - u) ^ 2 + (1753964085301498049613900361414169603747575247879654411114393499781415892439 / 216000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 11 * (1 - u) ^ 1 + (2182777429735117861442306697544035663685898261486150317538527213747291336843622039 / 3456000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 12 := by dsimp only [u]; ring
    rw [heq]; positivity


set_option maxHeartbeats 800000 in
lemma regime1B_n4_neg (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    let x := 4 - y
    let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log ((4 : ℝ) + 1)))
    let g := fun k : ℕ => Real.log ((4 : ℝ) + 1) - Real.log k
    let S := ∑ k ∈ Icc 1 4, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 4, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 4, w k * g k ^ 2) := by
  dsimp only
  rw [show ((4 : ℝ) + 1) = (5 : ℝ) by norm_num]
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have h5 := log_five_bounds
  have h7 := log_seven_bounds
  have hl1 : Real.log (1 : ℝ) = 0 := Real.log_one
  have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hl6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hl8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring

  have ht1 := term_taylor_neg_delta 1 5 (by norm_num) (by norm_num) y (80471 / 50000 : ℝ) (32189 / 20000 : ℝ) (2237 / 1000 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have ht2 := term_taylor_neg_delta 2 5 (by norm_num) (by norm_num) y (91627 / 100000 : ℝ) (91631 / 100000 : ℝ) (791 / 500 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have ht3 := term_taylor_neg_delta 3 5 (by norm_num) (by norm_num) y (1277 / 2500 : ℝ) (10217 / 20000 : ℝ) (1291 / 1000 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have ht4 := term_taylor_neg_delta 4 5 (by norm_num) (by norm_num) y (2789 / 12500 : ℝ) (22317 / 100000 : ℝ) (1119 / 1000 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have hM1_nn : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 4, Real.exp ((4 - y) * (Real.log (k : ℝ) - Real.log (5 : ℝ))) *
      (Real.log (5 : ℝ) - Real.log (k : ℝ)) := by
    apply sum_nonneg
    intro k hk
    have hk1 : 0 < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkn : (k : ℝ) ≤ (5 : ℝ) := by exact_mod_cast (show k ≤ 5 by have := (Finset.mem_Icc.mp hk).2; omega)
    exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (Real.log_le_log hk1 hkn))
  rw [sum_Icc_1_4, sum_Icc_1_4, sum_Icc_1_4]
  rw [sum_Icc_1_4] at hM1_nn
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at hM1_nn ⊢
  refine moment_combine_bounds _ _ _ ((354 / 625 : ℝ) + (5738163 / 31250000 : ℝ) * y + (124754051973 / 3125000000000 : ℝ) * y ^ 2 + (1254822621579791 / 156250000000000000 : ℝ) * y ^ 3) ((354 / 625 : ℝ) + (5739039 / 31250000 : ℝ) * y + (49912740401 / 1250000000000 : ℝ) * y ^ 2 + (5020445096031089 / 625000000000000000 : ℝ) * y ^ 3 + (169526241659206010147979 / 62500000000000000000000000 : ℝ) * y ^ 4) ((5738163 / 31250000 : ℝ) + (124754051973 / 1562500000000 : ℝ) * y + (3764467864739373 / 156250000000000000 : ℝ) * y ^ 2 + (25141202024752270883 / 3906250000000000000000 : ℝ) * y ^ 3) ((49912740401 / 625000000000 : ℝ) + (15061335288093267 / 312500000000000000 : ℝ) * y + (1207037595922294587481 / 62500000000000000000000 : ℝ) * y ^ 2 + (40157332423026619742030093 / 6250000000000000000000000000 : ℝ) * y ^ 3 + (580799312180462523095350179970803 / 156250000000000000000000000000000000 : ℝ) * y ^ 4)
    (by positivity) hM1_nn (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · let u : ℝ := 2 * y
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have heq : (5738163 / 31250000 : ℝ) + (124754051973 / 1562500000000 : ℝ) * y + (3764467864739373 / 156250000000000000 : ℝ) * y ^ 2 + (25141202024752270883 / 3906250000000000000000 : ℝ) * y ^ 3 = (5738163 / 31250000 : ℝ) * (1 - u) ^ 3 + (1846202951973 / 3125000000000 : ℝ) * u ^ 1 * (1 - u) ^ 2 + (397955868653939373 / 625000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 1 + (7199068114991720920883 / 31250000000000000000000 : ℝ) * u ^ 3 := by dsimp only [u]; ring
    rw [heq]; positivity
  · dsimp only at ht1 ht2 ht3 ht4; linarith only [ht1.1, ht2.1, ht3.1, ht4.1]
  · dsimp only at ht1 ht2 ht3 ht4; linarith only [ht1.2.1, ht2.2.1, ht3.2.1, ht4.2.1]
  · dsimp only at ht1 ht2 ht3 ht4; linarith only [ht1.2.2.1, ht2.2.2.1, ht3.2.2.1, ht4.2.2.1]
  · dsimp only at ht1 ht2 ht3 ht4; linarith only [ht1.2.2.2, ht2.2.2.2, ht3.2.2.2, ht4.2.2.2]
  · let u : ℝ := 2 * y
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have heq : (1 + 2 * ((354 / 625 : ℝ) + (5738163 / 31250000 : ℝ) * y + (124754051973 / 3125000000000 : ℝ) * y ^ 2 + (1254822621579791 / 156250000000000000 : ℝ) * y ^ 3)) * ((5738163 / 31250000 : ℝ) + (124754051973 / 1562500000000 : ℝ) * y + (3764467864739373 / 156250000000000000 : ℝ) * y ^ 2 + (25141202024752270883 / 3906250000000000000000 : ℝ) * y ^ 3) ^ 2 -
        ((354 / 625 : ℝ) + (5739039 / 31250000 : ℝ) * y + (49912740401 / 1250000000000 : ℝ) * y ^ 2 + (5020445096031089 / 625000000000000000 : ℝ) * y ^ 3 + (169526241659206010147979 / 62500000000000000000000000 : ℝ) * y ^ 4) * (1 + ((354 / 625 : ℝ) + (5739039 / 31250000 : ℝ) * y + (49912740401 / 1250000000000 : ℝ) * y ^ 2 + (5020445096031089 / 625000000000000000 : ℝ) * y ^ 3 + (169526241659206010147979 / 62500000000000000000000000 : ℝ) * y ^ 4)) * ((49912740401 / 625000000000 : ℝ) + (15061335288093267 / 312500000000000000 : ℝ) * y + (1207037595922294587481 / 62500000000000000000000 : ℝ) * y ^ 2 + (40157332423026619742030093 / 6250000000000000000000000000 : ℝ) * y ^ 3 + (580799312180462523095350179970803 / 156250000000000000000000000000000000 : ℝ) * y ^ 4) =
        (322948503344031 / 305175781250000000 : ℝ) * (1 - u) ^ 12 + (40094848007967504159 / 3051757812500000000000 : ℝ) * u ^ 1 * (1 - u) ^ 11 + (1825743668762141393363494573 / 24414062500000000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 10 + (1260032430073717112547500347571389 / 4882812500000000000000000000000000 : ℝ) * u ^ 3 * (1 - u) ^ 9 + (1173979771491981068060523039770354278703469 / 1953125000000000000000000000000000000000000 : ℝ) * u ^ 4 * (1 - u) ^ 8 + (388670028331364167076053223097598250826930507267 / 390625000000000000000000000000000000000000000000 : ℝ) * u ^ 5 * (1 - u) ^ 7 + (187364322053513900992083344299204322287326572826553329 / 156250000000000000000000000000000000000000000000000000 : ℝ) * u ^ 6 * (1 - u) ^ 6 + (33086566869755756441125421571288285845157915801423626326221 / 31250000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 7 * (1 - u) ^ 5 + (2120774759344067779463559766754792475277212840535307715971586299553 / 3125000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 8 * (1 - u) ^ 4 + (192086542166908560777748692524824971239222520982385970308318835219284509 / 625000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 9 * (1 - u) ^ 3 + (23274784210337027999979604314131720949933346167803055909856825122578811321399 / 250000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 10 * (1 - u) ^ 2 + (843933645066124798229006524566989067927002050949986908458253771018080607010959443 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 11 * (1 - u) ^ 1 + (3446029726089864852345981522393408560034966418824785670795044899935060610951185642323877 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 12 := by dsimp only [u]; ring
    rw [heq]; positivity


set_option maxHeartbeats 800000 in
lemma regime1B_n5_pos (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    let x := 4 + y
    let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log ((5 : ℝ) + 1)))
    let g := fun k : ℕ => Real.log ((5 : ℝ) + 1) - Real.log k
    let S := ∑ k ∈ Icc 1 5, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 5, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 5, w k * g k ^ 2) := by
  dsimp only
  rw [show ((5 : ℝ) + 1) = (6 : ℝ) by norm_num]
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have h5 := log_five_bounds
  have h7 := log_seven_bounds
  have hl1 : Real.log (1 : ℝ) = 0 := Real.log_one
  have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hl6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hl8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring

  have ht1 := term_taylor_pos_delta 1 6 (by norm_num) (by norm_num) y (89587 / 50000 : ℝ) (179177 / 100000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have ht2 := term_taylor_pos_delta 2 6 (by norm_num) (by norm_num) y (109859 / 100000 : ℝ) (109863 / 100000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have ht3 := term_taylor_pos_delta 3 6 (by norm_num) (by norm_num) y (2166 / 3125 : ℝ) (69317 / 100000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have ht4 := term_taylor_pos_delta 4 6 (by norm_num) (by norm_num) y (1267 / 3125 : ℝ) (40549 / 100000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have ht5 := term_taylor_pos_delta 5 6 (by norm_num) (by norm_num) y (18229 / 100000 : ℝ) (3647 / 20000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hM1_nn : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 5, Real.exp ((4 + y) * (Real.log (k : ℝ) - Real.log (6 : ℝ))) *
      (Real.log (6 : ℝ) - Real.log (k : ℝ)) := by
    apply sum_nonneg
    intro k hk
    have hk1 : 0 < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkn : (k : ℝ) ≤ (6 : ℝ) := by exact_mod_cast (show k ≤ 6 by have := (Finset.mem_Icc.mp hk).2; omega)
    exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (Real.log_le_log hk1 hkn))
  rw [sum_Icc_1_5, sum_Icc_1_5, sum_Icc_1_5]
  rw [sum_Icc_1_5] at hM1_nn
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at hM1_nn ⊢
  refine moment_combine_bounds _ _ _ ((979 / 1296 : ℝ) + (-29329081 / 129600000 : ℝ) * y + (1242845896477 / 25920000000000 : ℝ) * y ^ 2 + (-74804107183459657 / 7776000000000000000 : ℝ) * y ^ 3) ((979 / 1296 : ℝ) + (-29323579 / 129600000 : ℝ) * y + (414385905841 / 8640000000000 : ℝ) * y ^ 2 + (-14957122170350657 / 1555200000000000000 : ℝ) * y ^ 3 + (1997601736166152974833 / 1036800000000000000000000 : ℝ) * y ^ 4) ((29323579 / 129600000 : ℝ) + (-248600358281 / 2592000000000 : ℝ) * y + (14957122170350657 / 518400000000000000 : ℝ) * y ^ 2 + (-5992460119596746319157 / 777600000000000000000000 : ℝ) * y ^ 3) ((414385905841 / 4320000000000 : ℝ) + (-74797940899711379 / 1296000000000000000 : ℝ) * y + (1997601736166152974833 / 86400000000000000000000 : ℝ) * y ^ 2 + (-599627438478709657469847293 / 77760000000000000000000000000 : ℝ) * y ^ 3 + (881106317738739568679083593763 / 384000000000000000000000000000000 : ℝ) * y ^ 4)
    (by positivity) hM1_nn (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · let u : ℝ := 2 * y
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have heq : (29323579 / 129600000 : ℝ) + (-248600358281 / 2592000000000 : ℝ) * y + (14957122170350657 / 518400000000000000 : ℝ) * y ^ 2 + (-5992460119596746319157 / 777600000000000000000000 : ℝ) * y ^ 3 = (29323579 / 129600000 : ℝ) * (1 - u) ^ 3 + (3270229121719 / 5184000000000 : ℝ) * u ^ 1 * (1 - u) ^ 2 + (1223608627545550657 / 2073600000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 1 + (1148090268454255224680843 / 6220800000000000000000000 : ℝ) * u ^ 3 := by dsimp only [u]; ring
    rw [heq]; positivity
  · dsimp only at ht1 ht2 ht3 ht4 ht5; linarith only [ht1.1, ht2.1, ht3.1, ht4.1, ht5.1]
  · dsimp only at ht1 ht2 ht3 ht4 ht5; linarith only [ht1.2.1, ht2.2.1, ht3.2.1, ht4.2.1, ht5.2.1]
  · dsimp only at ht1 ht2 ht3 ht4 ht5; linarith only [ht1.2.2.1, ht2.2.2.1, ht3.2.2.1, ht4.2.2.1, ht5.2.2.1]
  · dsimp only at ht1 ht2 ht3 ht4 ht5; linarith only [ht1.2.2.2, ht2.2.2.2, ht3.2.2.2, ht4.2.2.2, ht5.2.2.2]
  · let u : ℝ := 2 * y
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have heq : (1 + 2 * ((979 / 1296 : ℝ) + (-29329081 / 129600000 : ℝ) * y + (1242845896477 / 25920000000000 : ℝ) * y ^ 2 + (-74804107183459657 / 7776000000000000000 : ℝ) * y ^ 3)) * ((29323579 / 129600000 : ℝ) + (-248600358281 / 2592000000000 : ℝ) * y + (14957122170350657 / 518400000000000000 : ℝ) * y ^ 2 + (-5992460119596746319157 / 777600000000000000000000 : ℝ) * y ^ 3) ^ 2 -
        ((979 / 1296 : ℝ) + (-29323579 / 129600000 : ℝ) * y + (414385905841 / 8640000000000 : ℝ) * y ^ 2 + (-14957122170350657 / 1555200000000000000 : ℝ) * y ^ 3 + (1997601736166152974833 / 1036800000000000000000000 : ℝ) * y ^ 4) * (1 + ((979 / 1296 : ℝ) + (-29323579 / 129600000 : ℝ) * y + (414385905841 / 8640000000000 : ℝ) * y ^ 2 + (-14957122170350657 / 1555200000000000000 : ℝ) * y ^ 3 + (1997601736166152974833 / 1036800000000000000000000 : ℝ) * y ^ 4)) * ((414385905841 / 4320000000000 : ℝ) + (-74797940899711379 / 1296000000000000000 : ℝ) * y + (1997601736166152974833 / 86400000000000000000000 : ℝ) * y ^ 2 + (-599627438478709657469847293 / 77760000000000000000000000000 : ℝ) * y ^ 3 + (881106317738739568679083593763 / 384000000000000000000000000000000 : ℝ) * y ^ 4) =
        (29232469181346539 / 21767823360000000000 : ℝ) * (1 - u) ^ 12 + (67720224409838152427291 / 4353564672000000000000000 : ℝ) * u ^ 1 * (1 - u) ^ 11 + (143849864433239226600391314239 / 1741425868800000000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 10 + (277859779448010570073806805533174473 / 1044855521280000000000000000000000000 : ℝ) * u ^ 3 * (1 - u) ^ 9 + (483039885854195288501136615301459904263993 / 835884417024000000000000000000000000000000 : ℝ) * u ^ 4 * (1 - u) ^ 8 + (37301265453285326403839428713132654418719085399 / 41794220851200000000000000000000000000000000000 : ℝ) * u ^ 5 * (1 - u) ^ 7 + (100680722161027371477498874462588380865274157548338903 / 100306130042880000000000000000000000000000000000000000 : ℝ) * u ^ 6 * (1 - u) ^ 6 + (1844105150994302019871475175419713154268088326166623419387 / 2229025112064000000000000000000000000000000000000000000000 : ℝ) * u ^ 7 * (1 - u) ^ 5 + (1059846808512017637945856685894762365911101058339232859867221559 / 2139864107581440000000000000000000000000000000000000000000000000 : ℝ) * u ^ 8 * (1 - u) ^ 4 + (1345833105890178474802629735070008430196797561204904247366862225968053 / 6419592322744320000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 9 * (1 - u) ^ 3 + (152562301432518532475480109166078083736750498970932584789394248308530183219 / 2567836929097728000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 10 * (1 - u) ^ 2 + (5181858670340380737316078583328516469803756161059613401466132316108013584559861 / 513567385819545600000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 11 * (1 - u) ^ 1 + (317676787035146008371806029699128632778497859336329997089211932301326076391977767399 / 410853908655636480000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 12 := by dsimp only [u]; ring
    rw [heq]; positivity


set_option maxHeartbeats 800000 in
lemma regime1B_n5_neg (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    let x := 4 - y
    let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log ((5 : ℝ) + 1)))
    let g := fun k : ℕ => Real.log ((5 : ℝ) + 1) - Real.log k
    let S := ∑ k ∈ Icc 1 5, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 5, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 5, w k * g k ^ 2) := by
  dsimp only
  rw [show ((5 : ℝ) + 1) = (6 : ℝ) by norm_num]
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have h5 := log_five_bounds
  have h7 := log_seven_bounds
  have hl1 : Real.log (1 : ℝ) = 0 := Real.log_one
  have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hl6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hl8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring

  have ht1 := term_taylor_neg_delta 1 6 (by norm_num) (by norm_num) y (89587 / 50000 : ℝ) (179177 / 100000 : ℝ) (49 / 20 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have ht2 := term_taylor_neg_delta 2 6 (by norm_num) (by norm_num) y (109859 / 100000 : ℝ) (109863 / 100000 : ℝ) (1733 / 1000 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have ht3 := term_taylor_neg_delta 3 6 (by norm_num) (by norm_num) y (2166 / 3125 : ℝ) (69317 / 100000 : ℝ) (283 / 200 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have ht4 := term_taylor_neg_delta 4 6 (by norm_num) (by norm_num) y (1267 / 3125 : ℝ) (40549 / 100000 : ℝ) (49 / 40 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have ht5 := term_taylor_neg_delta 5 6 (by norm_num) (by norm_num) y (18229 / 100000 : ℝ) (3647 / 20000 : ℝ) (137 / 125 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have hM1_nn : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 5, Real.exp ((4 - y) * (Real.log (k : ℝ) - Real.log (6 : ℝ))) *
      (Real.log (6 : ℝ) - Real.log (k : ℝ)) := by
    apply sum_nonneg
    intro k hk
    have hk1 : 0 < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkn : (k : ℝ) ≤ (6 : ℝ) := by exact_mod_cast (show k ≤ 6 by have := (Finset.mem_Icc.mp hk).2; omega)
    exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (Real.log_le_log hk1 hkn))
  rw [sum_Icc_1_5, sum_Icc_1_5, sum_Icc_1_5]
  rw [sum_Icc_1_5] at hM1_nn
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at hM1_nn ⊢
  refine moment_combine_bounds _ _ _ ((979 / 1296 : ℝ) + (29323579 / 129600000 : ℝ) * y + (1242845896477 / 25920000000000 : ℝ) * y ^ 2 + (14957122170350657 / 1555200000000000000 : ℝ) * y ^ 3) ((979 / 1296 : ℝ) + (29329081 / 129600000 : ℝ) * y + (414385905841 / 8640000000000 : ℝ) * y ^ 2 + (74804107183459657 / 7776000000000000000 : ℝ) * y ^ 3 + (10134275149816996426132273 / 3110400000000000000000000000 : ℝ) * y ^ 4) ((29323579 / 129600000 : ℝ) + (1242845896477 / 12960000000000 : ℝ) * y + (14957122170350657 / 518400000000000000 : ℝ) * y ^ 2 + (5991425039552808927169 / 777600000000000000000000 : ℝ) * y ^ 3) ((414385905841 / 4320000000000 : ℝ) + (74804107183459657 / 1296000000000000000 : ℝ) * y + (1997601736166152974833 / 86400000000000000000000 : ℝ) * y ^ 2 + (599704356093848360428913881 / 77760000000000000000000000000 : ℝ) * y ^ 3 + (143958913526290442924632368144282937 / 31104000000000000000000000000000000000 : ℝ) * y ^ 4)
    (by positivity) hM1_nn (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · let u : ℝ := 2 * y
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have heq : (29323579 / 129600000 : ℝ) + (1242845896477 / 12960000000000 : ℝ) * y + (14957122170350657 / 518400000000000000 : ℝ) * y ^ 2 + (5991425039552808927169 / 777600000000000000000000 : ℝ) * y ^ 3 = (29323579 / 129600000 : ℝ) * (1 - u) ^ 3 + (18836993296477 / 25920000000000 : ℝ) * u ^ 1 * (1 - u) ^ 2 + (540448085868890219 / 691200000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 1 + (1756677598705084779927169 / 6220800000000000000000000 : ℝ) * u ^ 3 := by dsimp only [u]; ring
    rw [heq]; positivity
  · dsimp only at ht1 ht2 ht3 ht4 ht5; linarith only [ht1.1, ht2.1, ht3.1, ht4.1, ht5.1]
  · dsimp only at ht1 ht2 ht3 ht4 ht5; linarith only [ht1.2.1, ht2.2.1, ht3.2.1, ht4.2.1, ht5.2.1]
  · dsimp only at ht1 ht2 ht3 ht4 ht5; linarith only [ht1.2.2.1, ht2.2.2.1, ht3.2.2.1, ht4.2.2.1, ht5.2.2.1]
  · dsimp only at ht1 ht2 ht3 ht4 ht5; linarith only [ht1.2.2.2, ht2.2.2.2, ht3.2.2.2, ht4.2.2.2, ht5.2.2.2]
  · let u : ℝ := 2 * y
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have heq : (1 + 2 * ((979 / 1296 : ℝ) + (29323579 / 129600000 : ℝ) * y + (1242845896477 / 25920000000000 : ℝ) * y ^ 2 + (14957122170350657 / 1555200000000000000 : ℝ) * y ^ 3)) * ((29323579 / 129600000 : ℝ) + (1242845896477 / 12960000000000 : ℝ) * y + (14957122170350657 / 518400000000000000 : ℝ) * y ^ 2 + (5991425039552808927169 / 777600000000000000000000 : ℝ) * y ^ 3) ^ 2 -
        ((979 / 1296 : ℝ) + (29329081 / 129600000 : ℝ) * y + (414385905841 / 8640000000000 : ℝ) * y ^ 2 + (74804107183459657 / 7776000000000000000 : ℝ) * y ^ 3 + (10134275149816996426132273 / 3110400000000000000000000000 : ℝ) * y ^ 4) * (1 + ((979 / 1296 : ℝ) + (29329081 / 129600000 : ℝ) * y + (414385905841 / 8640000000000 : ℝ) * y ^ 2 + (74804107183459657 / 7776000000000000000 : ℝ) * y ^ 3 + (10134275149816996426132273 / 3110400000000000000000000000 : ℝ) * y ^ 4)) * ((414385905841 / 4320000000000 : ℝ) + (74804107183459657 / 1296000000000000000 : ℝ) * y + (1997601736166152974833 / 86400000000000000000000 : ℝ) * y ^ 2 + (599704356093848360428913881 / 77760000000000000000000000000 : ℝ) * y ^ 3 + (143958913526290442924632368144282937 / 31104000000000000000000000000000000000 : ℝ) * y ^ 4) =
        (29232469181346539 / 21767823360000000000 : ℝ) * (1 - u) ^ 12 + (14504084877463409123803 / 870712934400000000000000 : ℝ) * u ^ 1 * (1 - u) ^ 11 + (54986962636715784352856703413 / 580475289600000000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 10 + (341216140775974204283831842568883227 / 1044855521280000000000000000000000000 : ℝ) * u ^ 3 * (1 - u) ^ 9 + (635099186694776652885420198848320310228401309 / 835884417024000000000000000000000000000000000 : ℝ) * u ^ 4 * (1 - u) ^ 8 + (6997292240225650529423686959607466621533043215009 / 5572562780160000000000000000000000000000000000000 : ℝ) * u ^ 5 * (1 - u) ^ 7 + (75700300510862292964236168470736064436590152936390580207 / 50153065021440000000000000000000000000000000000000000000 : ℝ) * u ^ 6 * (1 - u) ^ 6 + (1331260237693060204677488012430740575359754345682659352814737 / 1003061300428800000000000000000000000000000000000000000000000 : ℝ) * u ^ 7 * (1 - u) ^ 5 + (9042639897324534972550863970192131106712983089422367302941930870451293 / 10699320537907200000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 8 * (1 - u) ^ 4 + (1459467256152234555213167418520827042974657179400776229686270541025950981011 / 3851755393646592000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 9 * (1 - u) ^ 3 + (96756371118652516707864853992648002202680178834046481611097409927744234380268061 / 855945643032576000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 10 * (1 - u) ^ 2 + (10285381287911921175306389190082327357227344918703348586203281696439366234627801903479 / 513567385819545600000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 11 * (1 - u) ^ 1 + (1946264965616101760727056305568874586046201664648431452201330131083670287018143781895761524327 / 1232561725966909440000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 12 := by dsimp only [u]; ring
    rw [heq]; positivity


set_option maxHeartbeats 800000 in
lemma regime1B_n6_pos (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    let x := 4 + y
    let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log ((6 : ℝ) + 1)))
    let g := fun k : ℕ => Real.log ((6 : ℝ) + 1) - Real.log k
    let S := ∑ k ∈ Icc 1 6, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 6, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 6, w k * g k ^ 2) := by
  dsimp only
  rw [show ((6 : ℝ) + 1) = (7 : ℝ) by norm_num]
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have h5 := log_five_bounds
  have h7 := log_seven_bounds
  have hl1 : Real.log (1 : ℝ) = 0 := Real.log_one
  have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hl6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hl8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring

  have ht1 := term_taylor_pos_delta 1 7 (by norm_num) (by norm_num) y (194589 / 100000 : ℝ) (194593 / 100000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have ht2 := term_taylor_pos_delta 2 7 (by norm_num) (by norm_num) y (62637 / 50000 : ℝ) (125279 / 100000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have ht3 := term_taylor_pos_delta 3 7 (by norm_num) (by norm_num) y (84727 / 100000 : ℝ) (84733 / 100000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have ht4 := term_taylor_pos_delta 4 7 (by norm_num) (by norm_num) y (55959 / 100000 : ℝ) (11193 / 20000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have ht5 := term_taylor_pos_delta 5 7 (by norm_num) (by norm_num) y (8411 / 25000 : ℝ) (33651 / 100000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have ht6 := term_taylor_pos_delta 6 7 (by norm_num) (by norm_num) y (3853 / 25000 : ℝ) (15419 / 100000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hM1_nn : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 6, Real.exp ((4 + y) * (Real.log (k : ℝ) - Real.log (7 : ℝ))) *
      (Real.log (7 : ℝ) - Real.log (k : ℝ)) := by
    apply sum_nonneg
    intro k hk
    have hk1 : 0 < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkn : (k : ℝ) ≤ (7 : ℝ) := by exact_mod_cast (show k ≤ 7 by have := (Finset.mem_Icc.mp hk).2; omega)
    exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (Real.log_le_log hk1 hkn))
  rw [sum_Icc_1_6, sum_Icc_1_6, sum_Icc_1_6]
  rw [sum_Icc_1_6] at hM1_nn
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at hM1_nn ⊢
  refine moment_combine_bounds _ _ _ ((325 / 343 : ℝ) + (-64404369 / 240100000 : ℝ) * y + (1343681271773 / 24010000000000 : ℝ) * y ^ 2 + (-53848566801447739 / 4802000000000000000 : ℝ) * y ^ 3) ((325 / 343 : ℝ) + (-4024301 / 15006250 : ℝ) * y + (76806072337 / 1372000000000 : ℝ) * y ^ 2 + (-40373813505049847 / 3601500000000000000 : ℝ) * y ^ 3 + (264010628288151186611 / 117600000000000000000000 : ℝ) * y ^ 4) ((4024301 / 15006250 : ℝ) + (-671946871083 / 6002500000000 : ℝ) * y + (40373813505049847 / 1200500000000000000 : ℝ) * y ^ 2 + (-1077964095130416899603 / 120050000000000000000000 : ℝ) * y ^ 3) ((76806072337 / 686000000000 : ℝ) + (-4038222052934913 / 60025000000000000 : ℝ) * y + (264010628288151186611 / 9800000000000000000000 : ℝ) * y ^ 2 + (-21583305567928041940624059 / 2401000000000000000000000000 : ℝ) * y ^ 3 + (885263350533873090447713163581 / 329280000000000000000000000000000 : ℝ) * y ^ 4)
    (by positivity) hM1_nn (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · let u : ℝ := 2 * y
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have heq : (4024301 / 15006250 : ℝ) + (-671946871083 / 6002500000000 : ℝ) * y + (40373813505049847 / 1200500000000000000 : ℝ) * y ^ 2 + (-1077964095130416899603 / 120050000000000000000000 : ℝ) * y ^ 3 = (4024301 / 15006250 : ℝ) * (1 - u) ^ 3 + (8986375528917 / 12005000000000 : ℝ) * u ^ 1 * (1 - u) ^ 2 + (3366145276638649847 / 4802000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 1 + (210796312919239552500397 / 960400000000000000000000 : ℝ) * u ^ 3 := by dsimp only [u]; ring
    rw [heq]; positivity
  · dsimp only at ht1 ht2 ht3 ht4 ht5 ht6; linarith only [ht1.1, ht2.1, ht3.1, ht4.1, ht5.1, ht6.1]
  · dsimp only at ht1 ht2 ht3 ht4 ht5 ht6; linarith only [ht1.2.1, ht2.2.1, ht3.2.1, ht4.2.1, ht5.2.1, ht6.2.1]
  · dsimp only at ht1 ht2 ht3 ht4 ht5 ht6; linarith only [ht1.2.2.1, ht2.2.2.1, ht3.2.2.1, ht4.2.2.1, ht5.2.2.1, ht6.2.2.1]
  · dsimp only at ht1 ht2 ht3 ht4 ht5 ht6; linarith only [ht1.2.2.2, ht2.2.2.2, ht3.2.2.2, ht4.2.2.2, ht5.2.2.2, ht6.2.2.2]
  · let u : ℝ := 2 * y
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have heq : (1 + 2 * ((325 / 343 : ℝ) + (-64404369 / 240100000 : ℝ) * y + (1343681271773 / 24010000000000 : ℝ) * y ^ 2 + (-53848566801447739 / 4802000000000000000 : ℝ) * y ^ 3)) * ((4024301 / 15006250 : ℝ) + (-671946871083 / 6002500000000 : ℝ) * y + (40373813505049847 / 1200500000000000000 : ℝ) * y ^ 2 + (-1077964095130416899603 / 120050000000000000000000 : ℝ) * y ^ 3) ^ 2 -
        ((325 / 343 : ℝ) + (-4024301 / 15006250 : ℝ) * y + (76806072337 / 1372000000000 : ℝ) * y ^ 2 + (-40373813505049847 / 3601500000000000000 : ℝ) * y ^ 3 + (264010628288151186611 / 117600000000000000000000 : ℝ) * y ^ 4) * (1 + ((325 / 343 : ℝ) + (-4024301 / 15006250 : ℝ) * y + (76806072337 / 1372000000000 : ℝ) * y ^ 2 + (-40373813505049847 / 3601500000000000000 : ℝ) * y ^ 3 + (264010628288151186611 / 117600000000000000000000 : ℝ) * y ^ 4)) * ((76806072337 / 686000000000 : ℝ) + (-4038222052934913 / 60025000000000000 : ℝ) * y + (264010628288151186611 / 9800000000000000000000 : ℝ) * y ^ 2 + (-21583305567928041940624059 / 2401000000000000000000000000 : ℝ) * y ^ 3 + (885263350533873090447713163581 / 329280000000000000000000000000000 : ℝ) * y ^ 4) =
        (7905400982955377 / 4943316857500000000 : ℝ) * (1 - u) ^ 12 + (32047908509378923720023 / 1730160900125000000000000 : ℝ) * u ^ 1 * (1 - u) ^ 11 + (217830319120789331742179533977 / 2214605952160000000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 10 + (5008729132911681246213099829316329 / 15818613944000000000000000000000000 : ℝ) * u ^ 3 * (1 - u) ^ 9 + (731297743358330916730174712732774001546749 / 1063010857036800000000000000000000000000000 : ℝ) * u ^ 4 * (1 - u) ^ 8 + (141118984703889926538504758319440637281931051551 / 132876357129600000000000000000000000000000000000 : ℝ) * u ^ 5 * (1 - u) ^ 7 + (761041958113419074899038034562754818961443936890547711 / 637806514222080000000000000000000000000000000000000000 : ℝ) * u ^ 6 * (1 - u) ^ 6 + (22815815346363859688712290812475449094916239341132932107 / 23243677632000000000000000000000000000000000000000000000 : ℝ) * u ^ 7 * (1 - u) ^ 5 + (62254480674178826971310341454467310224963483100452876474990823 / 106301085703680000000000000000000000000000000000000000000000000 : ℝ) * u ^ 8 * (1 - u) ^ 4 + (1257734288270873696390180249522471074147867126342806581686810363722871 / 5102452113776640000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 9 * (1 - u) ^ 3 + (484489569905685369791854973351254639911838023076143216940960898958445410379 / 6997648613179392000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 10 * (1 - u) ^ 2 + (5680690495855884832636322865621280568005770955939899924130661601669915918057727 / 489835402922557440000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 11 * (1 - u) ^ 1 + (272747218185098918505645209480517022523674509423497477110719451823628599681190541693 / 313494657870436761600000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 12 := by dsimp only [u]; ring
    rw [heq]; positivity


set_option maxHeartbeats 800000 in
lemma regime1B_n6_neg (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    let x := 4 - y
    let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log ((6 : ℝ) + 1)))
    let g := fun k : ℕ => Real.log ((6 : ℝ) + 1) - Real.log k
    let S := ∑ k ∈ Icc 1 6, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 6, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 6, w k * g k ^ 2) := by
  dsimp only
  rw [show ((6 : ℝ) + 1) = (7 : ℝ) by norm_num]
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have h5 := log_five_bounds
  have h7 := log_seven_bounds
  have hl1 : Real.log (1 : ℝ) = 0 := Real.log_one
  have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hl6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hl8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring

  have ht1 := term_taylor_neg_delta 1 7 (by norm_num) (by norm_num) y (194589 / 100000 : ℝ) (194593 / 100000 : ℝ) (1323 / 500 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have ht2 := term_taylor_neg_delta 2 7 (by norm_num) (by norm_num) y (62637 / 50000 : ℝ) (125279 / 100000 : ℝ) (1871 / 1000 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have ht3 := term_taylor_neg_delta 3 7 (by norm_num) (by norm_num) y (84727 / 100000 : ℝ) (84733 / 100000 : ℝ) (191 / 125 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have ht4 := term_taylor_neg_delta 4 7 (by norm_num) (by norm_num) y (55959 / 100000 : ℝ) (11193 / 20000 : ℝ) (1323 / 1000 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have ht5 := term_taylor_neg_delta 5 7 (by norm_num) (by norm_num) y (8411 / 25000 : ℝ) (33651 / 100000 : ℝ) (148 / 125 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have ht6 := term_taylor_neg_delta 6 7 (by norm_num) (by norm_num) y (3853 / 25000 : ℝ) (15419 / 100000 : ℝ) (1081 / 1000 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have hM1_nn : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 6, Real.exp ((4 - y) * (Real.log (k : ℝ) - Real.log (7 : ℝ))) *
      (Real.log (7 : ℝ) - Real.log (k : ℝ)) := by
    apply sum_nonneg
    intro k hk
    have hk1 : 0 < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkn : (k : ℝ) ≤ (7 : ℝ) := by exact_mod_cast (show k ≤ 7 by have := (Finset.mem_Icc.mp hk).2; omega)
    exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (Real.log_le_log hk1 hkn))
  rw [sum_Icc_1_6, sum_Icc_1_6, sum_Icc_1_6]
  rw [sum_Icc_1_6] at hM1_nn
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at hM1_nn ⊢
  refine moment_combine_bounds _ _ _ ((325 / 343 : ℝ) + (4024301 / 15006250 : ℝ) * y + (1343681271773 / 24010000000000 : ℝ) * y ^ 2 + (40373813505049847 / 3601500000000000000 : ℝ) * y ^ 3) ((325 / 343 : ℝ) + (64404369 / 240100000 : ℝ) * y + (76806072337 / 1372000000000 : ℝ) * y ^ 2 + (53848566801447739 / 4802000000000000000 : ℝ) * y ^ 3 + (10949323681969684461612343 / 2881200000000000000000000000 : ℝ) * y ^ 4) ((4024301 / 15006250 : ℝ) + (1343681271773 / 12005000000000 : ℝ) * y + (40373813505049847 / 1200500000000000000 : ℝ) * y ^ 2 + (10346171877279665009 / 1152480000000000000000 : ℝ) * y ^ 3) ((76806072337 / 686000000000 : ℝ) + (161545700404343217 / 2401000000000000000 : ℝ) * y + (264010628288151186611 / 9800000000000000000000 : ℝ) * y ^ 2 + (431737790509490114048094363 / 48020000000000000000000000000 : ℝ) * y ^ 3 + (158353123294476202621114566641843479 / 28812000000000000000000000000000000000 : ℝ) * y ^ 4)
    (by positivity) hM1_nn (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · let u : ℝ := 2 * y
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have heq : (4024301 / 15006250 : ℝ) + (1343681271773 / 12005000000000 : ℝ) * y + (40373813505049847 / 1200500000000000000 : ℝ) * y ^ 2 + (10346171877279665009 / 1152480000000000000000 : ℝ) * y ^ 3 = (4024301 / 15006250 : ℝ) * (1 - u) ^ 3 + (20660326071773 / 24010000000000 : ℝ) * u ^ 1 * (1 - u) ^ 2 + (4441175282214249847 / 4802000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 1 + (3076368036567807371249 / 9219840000000000000000 : ℝ) * u ^ 3 := by dsimp only [u]; ring
    rw [heq]; positivity
  · dsimp only at ht1 ht2 ht3 ht4 ht5 ht6; linarith only [ht1.1, ht2.1, ht3.1, ht4.1, ht5.1, ht6.1]
  · dsimp only at ht1 ht2 ht3 ht4 ht5 ht6; linarith only [ht1.2.1, ht2.2.1, ht3.2.1, ht4.2.1, ht5.2.1, ht6.2.1]
  · dsimp only at ht1 ht2 ht3 ht4 ht5 ht6; linarith only [ht1.2.2.1, ht2.2.2.1, ht3.2.2.1, ht4.2.2.1, ht5.2.2.1, ht6.2.2.1]
  · dsimp only at ht1 ht2 ht3 ht4 ht5 ht6; linarith only [ht1.2.2.2, ht2.2.2.2, ht3.2.2.2, ht4.2.2.2, ht5.2.2.2, ht6.2.2.2]
  · let u : ℝ := 2 * y
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have heq : (1 + 2 * ((325 / 343 : ℝ) + (4024301 / 15006250 : ℝ) * y + (1343681271773 / 24010000000000 : ℝ) * y ^ 2 + (40373813505049847 / 3601500000000000000 : ℝ) * y ^ 3)) * ((4024301 / 15006250 : ℝ) + (1343681271773 / 12005000000000 : ℝ) * y + (40373813505049847 / 1200500000000000000 : ℝ) * y ^ 2 + (10346171877279665009 / 1152480000000000000000 : ℝ) * y ^ 3) ^ 2 -
        ((325 / 343 : ℝ) + (64404369 / 240100000 : ℝ) * y + (76806072337 / 1372000000000 : ℝ) * y ^ 2 + (53848566801447739 / 4802000000000000000 : ℝ) * y ^ 3 + (10949323681969684461612343 / 2881200000000000000000000000 : ℝ) * y ^ 4) * (1 + ((325 / 343 : ℝ) + (64404369 / 240100000 : ℝ) * y + (76806072337 / 1372000000000 : ℝ) * y ^ 2 + (53848566801447739 / 4802000000000000000 : ℝ) * y ^ 3 + (10949323681969684461612343 / 2881200000000000000000000000 : ℝ) * y ^ 4)) * ((76806072337 / 686000000000 : ℝ) + (161545700404343217 / 2401000000000000000 : ℝ) * y + (264010628288151186611 / 9800000000000000000000 : ℝ) * y ^ 2 + (431737790509490114048094363 / 48020000000000000000000000000 : ℝ) * y ^ 3 + (158353123294476202621114566641843479 / 28812000000000000000000000000000000000 : ℝ) * y ^ 4) =
        (7905400982955377 / 4943316857500000000 : ℝ) * (1 - u) ^ 12 + (548740483364114542554559 / 27682574402000000000000000 : ℝ) * u ^ 1 * (1 - u) ^ 11 + (1247308828800264660396829888097 / 11073029760800000000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 10 + (2578118403743126200031070028567067269 / 6643817856480000000000000000000000000 : ℝ) * u ^ 3 * (1 - u) ^ 9 + (479411028130762330133820024814764240644612293 / 531505428518400000000000000000000000000000000 : ℝ) * u ^ 4 * (1 - u) ^ 8 + (65925527415273461222144982135296323588501213477949 / 44292119043200000000000000000000000000000000000000 : ℝ) * u ^ 5 * (1 - u) ^ 7 + (569078304780929467555145914864015934798014156831063119511 / 318903257111040000000000000000000000000000000000000000000 : ℝ) * u ^ 6 * (1 - u) ^ 6 + (33208931490734933647931769000012363500638483686925788806434187 / 21260217140736000000000000000000000000000000000000000000000000 : ℝ) * u ^ 7 * (1 - u) ^ 5 + (25187706053821776540156058904687361676979452504532648914109751097945799 / 25512260568883200000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 8 * (1 - u) ^ 4 + (13388909168612566103561957253073136844775459765251419128507860728072529763943 / 30614712682659840000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 9 * (1 - u) ^ 3 + (522545374828586348048037308790399895411155529857094914626831340386477370544230359 / 4081961691021312000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 10 * (1 - u) ^ 2 + (5988047392579881248759077095963350184691199124132447113306645301073853577101865852149 / 272130779401420800000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 11 * (1 - u) ^ 1 + (179677229202452938600831096164659524142987634590389490436982564201059389561123754205363445681 / 108852311760568320000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 12 := by dsimp only [u]; ring
    rw [heq]; positivity


set_option maxHeartbeats 800000 in
lemma regime1B_n7_pos (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    let x := 4 + y
    let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log ((7 : ℝ) + 1)))
    let g := fun k : ℕ => Real.log ((7 : ℝ) + 1) - Real.log k
    let S := ∑ k ∈ Icc 1 7, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 7, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 7, w k * g k ^ 2) := by
  dsimp only
  rw [show ((7 : ℝ) + 1) = (8 : ℝ) by norm_num]
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have h5 := log_five_bounds
  have h7 := log_seven_bounds
  have hl1 : Real.log (1 : ℝ) = 0 := Real.log_one
  have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hl6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hl8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring

  have ht1 := term_taylor_pos_delta 1 8 (by norm_num) (by norm_num) y (103971 / 50000 : ℝ) (41589 / 20000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have ht2 := term_taylor_pos_delta 2 8 (by norm_num) (by norm_num) y (138627 / 100000 : ℝ) (138631 / 100000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have ht3 := term_taylor_pos_delta 3 8 (by norm_num) (by norm_num) y (613 / 625 : ℝ) (19617 / 20000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have ht4 := term_taylor_pos_delta 4 8 (by norm_num) (by norm_num) y (2166 / 3125 : ℝ) (69317 / 100000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have ht5 := term_taylor_pos_delta 5 8 (by norm_num) (by norm_num) y (46997 / 100000 : ℝ) (47003 / 100000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have ht6 := term_taylor_pos_delta 6 8 (by norm_num) (by norm_num) y (5753 / 20000 : ℝ) (28771 / 100000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have ht7 := term_taylor_pos_delta 7 8 (by norm_num) (by norm_num) y (13349 / 100000 : ℝ) (3339 / 25000 : ℝ) hy0 (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hM1_nn : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 7, Real.exp ((4 + y) * (Real.log (k : ℝ) - Real.log (8 : ℝ))) *
      (Real.log (8 : ℝ) - Real.log (k : ℝ)) := by
    apply sum_nonneg
    intro k hk
    have hk1 : 0 < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkn : (k : ℝ) ≤ (8 : ℝ) := by exact_mod_cast (show k ≤ 8 by have := (Finset.mem_Icc.mp hk).2; omega)
    exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (Real.log_le_log hk1 hkn))
  rw [sum_Icc_1_7, sum_Icc_1_7, sum_Icc_1_7]
  rw [sum_Icc_1_7] at hM1_nn
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at hM1_nn ⊢
  refine moment_combine_bounds _ _ _ ((1169 / 1024 : ℝ) + (-5073917 / 16384000 : ℝ) * y + (2620208408659 / 40960000000000 : ℝ) * y ^ 2 + (-314805590150381081 / 24576000000000000000 : ℝ) * y ^ 3) ((1169 / 1024 : ℝ) + (-1585223 / 5120000 : ℝ) * y + (5241941432307 / 81920000000000 : ℝ) * y ^ 2 + (-157359113180267129 / 12288000000000000000 : ℝ) * y ^ 3 + (8400579109211938040353 / 3276800000000000000000000 : ℝ) * y ^ 4) ((1585223 / 5120000 : ℝ) + (-1048235805413 / 8192000000000 : ℝ) * y + (157359113180267129 / 4096000000000000000 : ℝ) * y ^ 2 + (-25200116704109071935397 / 2457600000000000000000000 : ℝ) * y ^ 3) ((5241941432307 / 40960000000000 : ℝ) + (-314776464236686739 / 4096000000000000000 : ℝ) * y + (25201737327635814121059 / 819200000000000000000000 : ℝ) * y ^ 2 + (-2522700240484836983210653949 / 245760000000000000000000000000 : ℝ) * y ^ 3 + (100813335856164758402835628766369 / 32768000000000000000000000000000000 : ℝ) * y ^ 4)
    (by positivity) hM1_nn (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · let u : ℝ := 2 * y
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have heq : (1585223 / 5120000 : ℝ) + (-1048235805413 / 8192000000000 : ℝ) * y + (157359113180267129 / 4096000000000000000 : ℝ) * y ^ 2 + (-25200116704109071935397 / 2457600000000000000000000 : ℝ) * y ^ 3 = (1585223 / 5120000 : ℝ) * (1 - u) ^ 3 + (14169904994587 / 16384000000000 : ℝ) * u ^ 1 * (1 - u) ^ 2 + (13279028302354267129 / 16384000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 1 + (4993004172616611482864603 / 19660800000000000000000000 : ℝ) * u ^ 3 := by dsimp only [u]; ring
    rw [heq]; positivity
  · dsimp only at ht1 ht2 ht3 ht4 ht5 ht6 ht7; linarith only [ht1.1, ht2.1, ht3.1, ht4.1, ht5.1, ht6.1, ht7.1]
  · dsimp only at ht1 ht2 ht3 ht4 ht5 ht6 ht7; linarith only [ht1.2.1, ht2.2.1, ht3.2.1, ht4.2.1, ht5.2.1, ht6.2.1, ht7.2.1]
  · dsimp only at ht1 ht2 ht3 ht4 ht5 ht6 ht7; linarith only [ht1.2.2.1, ht2.2.2.1, ht3.2.2.1, ht4.2.2.1, ht5.2.2.1, ht6.2.2.1, ht7.2.2.1]
  · dsimp only at ht1 ht2 ht3 ht4 ht5 ht6 ht7; linarith only [ht1.2.2.2, ht2.2.2.2, ht3.2.2.2, ht4.2.2.2, ht5.2.2.2, ht6.2.2.2, ht7.2.2.2]
  · let u : ℝ := 2 * y
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have heq : (1 + 2 * ((1169 / 1024 : ℝ) + (-5073917 / 16384000 : ℝ) * y + (2620208408659 / 40960000000000 : ℝ) * y ^ 2 + (-314805590150381081 / 24576000000000000000 : ℝ) * y ^ 3)) * ((1585223 / 5120000 : ℝ) + (-1048235805413 / 8192000000000 : ℝ) * y + (157359113180267129 / 4096000000000000000 : ℝ) * y ^ 2 + (-25200116704109071935397 / 2457600000000000000000000 : ℝ) * y ^ 3) ^ 2 -
        ((1169 / 1024 : ℝ) + (-1585223 / 5120000 : ℝ) * y + (5241941432307 / 81920000000000 : ℝ) * y ^ 2 + (-157359113180267129 / 12288000000000000000 : ℝ) * y ^ 3 + (8400579109211938040353 / 3276800000000000000000000 : ℝ) * y ^ 4) * (1 + ((1169 / 1024 : ℝ) + (-1585223 / 5120000 : ℝ) * y + (5241941432307 / 81920000000000 : ℝ) * y ^ 2 + (-157359113180267129 / 12288000000000000000 : ℝ) * y ^ 3 + (8400579109211938040353 / 3276800000000000000000000 : ℝ) * y ^ 4)) * ((5241941432307 / 40960000000000 : ℝ) + (-314776464236686739 / 4096000000000000000 : ℝ) * y + (25201737327635814121059 / 819200000000000000000000 : ℝ) * y ^ 2 + (-2522700240484836983210653949 / 245760000000000000000000000000 : ℝ) * y ^ 3 + (100813335856164758402835628766369 / 32768000000000000000000000000000000 : ℝ) * y ^ 4) =
        (79233428907662381 / 42949672960000000000 : ℝ) * (1 - u) ^ 12 + (183540285319926880705003 / 8589934592000000000000000 : ℝ) * u ^ 1 * (1 - u) ^ 11 + (155935909028844692904226585399 / 1374389534720000000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 10 + (3011776021299050689960395535624860247 / 8246337208320000000000000000000000000 : ℝ) * u ^ 3 * (1 - u) ^ 9 + (3489511580786608498538665578934403829489473 / 4398046511104000000000000000000000000000000 : ℝ) * u ^ 4 * (1 - u) ^ 8 + (646159067676345936322854745210916938438182567497 / 527765581332480000000000000000000000000000000000 : ℝ) * u ^ 5 * (1 - u) ^ 7 + (120866683851903983692784691051953396217529347318133457 / 87960930222080000000000000000000000000000000000000000 : ℝ) * u ^ 6 * (1 - u) ^ 6 + (39685903978279772297848497608967176498923105891681336329299 / 35184372088832000000000000000000000000000000000000000000000 : ℝ) * u ^ 7 * (1 - u) ^ 5 + (45283226763147094860527566510093449183606752257099996280797067641 / 67553994410557440000000000000000000000000000000000000000000000000 : ℝ) * u ^ 8 * (1 - u) ^ 4 + (34081932619325520760830503269628619982155693987674269765468264608746809 / 121597189939003392000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 9 * (1 - u) ^ 3 + (6314388616206143024840325943279187954656374482243519234715134209975075929167 / 81064793292668928000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 10 * (1 - u) ^ 2 + (207981111102093170626284881335278094415223452930363177005913250468673742405522659 / 16212958658533785600000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 11 * (1 - u) ^ 1 + (36441453898828763929504541728940504021328478717826173561707715158056530789767373662533 / 38911100780481085440000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 12 := by dsimp only [u]; ring
    rw [heq]; positivity


set_option maxHeartbeats 800000 in
lemma regime1B_n7_neg (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    let x := 4 - y
    let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log ((7 : ℝ) + 1)))
    let g := fun k : ℕ => Real.log ((7 : ℝ) + 1) - Real.log k
    let S := ∑ k ∈ Icc 1 7, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 7, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 7, w k * g k ^ 2) := by
  dsimp only
  rw [show ((7 : ℝ) + 1) = (8 : ℝ) by norm_num]
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have h5 := log_five_bounds
  have h7 := log_seven_bounds
  have hl1 : Real.log (1 : ℝ) = 0 := Real.log_one
  have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hl6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hl8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring

  have ht1 := term_taylor_neg_delta 1 8 (by norm_num) (by norm_num) y (103971 / 50000 : ℝ) (41589 / 20000 : ℝ) (2829 / 1000 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have ht2 := term_taylor_neg_delta 2 8 (by norm_num) (by norm_num) y (138627 / 100000 : ℝ) (138631 / 100000 : ℝ) (2 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have ht3 := term_taylor_neg_delta 3 8 (by norm_num) (by norm_num) y (613 / 625 : ℝ) (19617 / 20000 : ℝ) (1633 / 1000 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have ht4 := term_taylor_neg_delta 4 8 (by norm_num) (by norm_num) y (2166 / 3125 : ℝ) (69317 / 100000 : ℝ) (283 / 200 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have ht5 := term_taylor_neg_delta 5 8 (by norm_num) (by norm_num) y (46997 / 100000 : ℝ) (47003 / 100000 : ℝ) (253 / 200 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have ht6 := term_taylor_neg_delta 6 8 (by norm_num) (by norm_num) y (5753 / 20000 : ℝ) (28771 / 100000 : ℝ) (231 / 200 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have ht7 := term_taylor_neg_delta 7 8 (by norm_num) (by norm_num) y (13349 / 100000 : ℝ) (3339 / 25000 : ℝ) (107 / 100 : ℝ) hy0 hy1 (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  have hM1_nn : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 7, Real.exp ((4 - y) * (Real.log (k : ℝ) - Real.log (8 : ℝ))) *
      (Real.log (8 : ℝ) - Real.log (k : ℝ)) := by
    apply sum_nonneg
    intro k hk
    have hk1 : 0 < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkn : (k : ℝ) ≤ (8 : ℝ) := by exact_mod_cast (show k ≤ 8 by have := (Finset.mem_Icc.mp hk).2; omega)
    exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (Real.log_le_log hk1 hkn))
  rw [sum_Icc_1_7, sum_Icc_1_7, sum_Icc_1_7]
  rw [sum_Icc_1_7] at hM1_nn
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at hM1_nn ⊢
  refine moment_combine_bounds _ _ _ ((1169 / 1024 : ℝ) + (1585223 / 5120000 : ℝ) * y + (2620208408659 / 40960000000000 : ℝ) * y ^ 2 + (157359113180267129 / 12288000000000000000 : ℝ) * y ^ 3) ((1169 / 1024 : ℝ) + (5073917 / 16384000 : ℝ) * y + (5241941432307 / 81920000000000 : ℝ) * y ^ 2 + (314805590150381081 / 24576000000000000000 : ℝ) * y ^ 3 + (2845402313984063325056961 / 655360000000000000000000000 : ℝ) * y ^ 4) ((1585223 / 5120000 : ℝ) + (2620208408659 / 20480000000000 : ℝ) * y + (157359113180267129 / 4096000000000000000 : ℝ) * y ^ 2 + (12597627911280438015697 / 1228800000000000000000000 : ℝ) * y ^ 3) ((5241941432307 / 40960000000000 : ℝ) + (314805590150381081 / 4096000000000000000 : ℝ) * y + (25201737327635814121059 / 819200000000000000000000 : ℝ) * y ^ 2 + (504612313491477116742710101 / 49152000000000000000000000000 : ℝ) * y ^ 3 + (41549044975593607860048517633740289 / 6553600000000000000000000000000000000 : ℝ) * y ^ 4)
    (by positivity) hM1_nn (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · let u : ℝ := 2 * y
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have heq : (1585223 / 5120000 : ℝ) + (2620208408659 / 20480000000000 : ℝ) * y + (157359113180267129 / 4096000000000000000 : ℝ) * y ^ 2 + (12597627911280438015697 / 1228800000000000000000000 : ℝ) * y ^ 3 = (1585223 / 5120000 : ℝ) * (1 - u) ^ 3 + (40665560408659 / 40960000000000 : ℝ) * u ^ 1 * (1 - u) ^ 2 + (17471666640107467129 / 16384000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 1 + (3779491273897600715415697 / 9830400000000000000000000 : ℝ) * u ^ 3 := by dsimp only [u]; ring
    rw [heq]; positivity
  · dsimp only at ht1 ht2 ht3 ht4 ht5 ht6 ht7; linarith only [ht1.1, ht2.1, ht3.1, ht4.1, ht5.1, ht6.1, ht7.1]
  · dsimp only at ht1 ht2 ht3 ht4 ht5 ht6 ht7; linarith only [ht1.2.1, ht2.2.1, ht3.2.1, ht4.2.1, ht5.2.1, ht6.2.1, ht7.2.1]
  · dsimp only at ht1 ht2 ht3 ht4 ht5 ht6 ht7; linarith only [ht1.2.2.1, ht2.2.2.1, ht3.2.2.1, ht4.2.2.1, ht5.2.2.1, ht6.2.2.1, ht7.2.2.1]
  · dsimp only at ht1 ht2 ht3 ht4 ht5 ht6 ht7; linarith only [ht1.2.2.2, ht2.2.2.2, ht3.2.2.2, ht4.2.2.2, ht5.2.2.2, ht6.2.2.2, ht7.2.2.2]
  · let u : ℝ := 2 * y
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have heq : (1 + 2 * ((1169 / 1024 : ℝ) + (1585223 / 5120000 : ℝ) * y + (2620208408659 / 40960000000000 : ℝ) * y ^ 2 + (157359113180267129 / 12288000000000000000 : ℝ) * y ^ 3)) * ((1585223 / 5120000 : ℝ) + (2620208408659 / 20480000000000 : ℝ) * y + (157359113180267129 / 4096000000000000000 : ℝ) * y ^ 2 + (12597627911280438015697 / 1228800000000000000000000 : ℝ) * y ^ 3) ^ 2 -
        ((1169 / 1024 : ℝ) + (5073917 / 16384000 : ℝ) * y + (5241941432307 / 81920000000000 : ℝ) * y ^ 2 + (314805590150381081 / 24576000000000000000 : ℝ) * y ^ 3 + (2845402313984063325056961 / 655360000000000000000000000 : ℝ) * y ^ 4) * (1 + ((1169 / 1024 : ℝ) + (5073917 / 16384000 : ℝ) * y + (5241941432307 / 81920000000000 : ℝ) * y ^ 2 + (314805590150381081 / 24576000000000000000 : ℝ) * y ^ 3 + (2845402313984063325056961 / 655360000000000000000000000 : ℝ) * y ^ 4)) * ((5241941432307 / 40960000000000 : ℝ) + (314805590150381081 / 4096000000000000000 : ℝ) * y + (25201737327635814121059 / 819200000000000000000000 : ℝ) * y ^ 2 + (504612313491477116742710101 / 49152000000000000000000000000 : ℝ) * y ^ 3 + (41549044975593607860048517633740289 / 6553600000000000000000000000000000000 : ℝ) * y ^ 4) =
        (79233428907662381 / 42949672960000000000 : ℝ) * (1 - u) ^ 12 + (392699971954125210394511 / 17179869184000000000000000 : ℝ) * u ^ 1 * (1 - u) ^ 11 + (3569166142785241792817108634337 / 27487790694400000000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 10 + (3687270393098062785288796860479647237 / 8246337208320000000000000000000000000 : ℝ) * u ^ 3 * (1 - u) ^ 9 + (685262968852258495273304994275174413523904811 / 659706976665600000000000000000000000000000000 : ℝ) * u ^ 4 * (1 - u) ^ 8 + (301178834336898037701097109768699297919676774188641 / 175921860444160000000000000000000000000000000000000 : ℝ) * u ^ 5 * (1 - u) ^ 7 + (324167518225218829554718531682769014440594793565241195193 / 158329674399744000000000000000000000000000000000000000000 : ℝ) * u ^ 6 * (1 - u) ^ 6 + (37656994430176714651837723462531181293913224641085072729721533 / 21110623253299200000000000000000000000000000000000000000000000 : ℝ) * u ^ 7 * (1 - u) ^ 5 + (15108173329098941867652900628829739874962872136841042440586160605544383 / 13510798882111488000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 8 * (1 - u) ^ 4 + (440058439814795169325872918636604972134881678263618004205205612480856785949 / 900719925474099200000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 9 * (1 - u) ^ 3 + (90647620535572477728340649954433646838149272182097308958704875651006729816631939 / 648518346341351424000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 10 * (1 - u) ^ 2 + (14989227242765331093230743795611852236854280698369347894016555390637900539053822801391 / 648518346341351424000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 11 * (1 - u) ^ 1 + (55888831602441740041741021255440311687148693389515725388242650448575583080199697742304743293 / 34587645138205409280000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 12 := by dsimp only [u]; ring
    rw [heq]; positivity


lemma regime1_all (n : ℕ) (hn : 4 ≤ n) (x : ℝ) (hx1 : 7 / 2 ≤ x) (hx2 : x ≤ 9 / 2) :
    let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log ((n : ℝ) + 1)))
    let g := fun k : ℕ => Real.log ((n : ℝ) + 1) - Real.log k
    let S := ∑ k ∈ Icc 1 n, w k
    0 ≤ (1 + 2 * S) * (∑ k ∈ Icc 1 n, w k * g k) ^ 2 -
      S * (1 + S) * (∑ k ∈ Icc 1 n, w k * g k ^ 2) := by
  by_cases hn8 : 8 ≤ n
  · exact regime1A_all n hn8 x hx1 hx2
  · have hn_cases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    by_cases hx4 : 4 ≤ x
    · have hy0 : 0 ≤ x - 4 := by linarith
      have hy1 : x - 4 ≤ 1 / 2 := by linarith
      have heq : 4 + (x - 4) = x := by ring
      rcases hn_cases with rfl | rfl | rfl | rfl
      · simpa only [heq, Nat.cast_ofNat] using regime1B_n4_pos (x - 4) hy0 hy1
      · simpa only [heq, Nat.cast_ofNat] using regime1B_n5_pos (x - 4) hy0 hy1
      · simpa only [heq, Nat.cast_ofNat] using regime1B_n6_pos (x - 4) hy0 hy1
      · simpa only [heq, Nat.cast_ofNat] using regime1B_n7_pos (x - 4) hy0 hy1
    · have hy0 : 0 ≤ 4 - x := by linarith
      have hy1 : 4 - x ≤ 1 / 2 := by linarith
      have heq : 4 - (4 - x) = x := by ring
      rcases hn_cases with rfl | rfl | rfl | rfl
      · simpa only [heq, Nat.cast_ofNat] using regime1B_n4_neg (4 - x) hy0 hy1
      · simpa only [heq, Nat.cast_ofNat] using regime1B_n5_neg (4 - x) hy0 hy1
      · simpa only [heq, Nat.cast_ofNat] using regime1B_n6_neg (4 - x) hy0 hy1
      · simpa only [heq, Nat.cast_ofNat] using regime1B_n7_neg (4 - x) hy0 hy1


/-! ## Section 6: Small-`m` ratio steps (`m <= 5`) and tightened tail (`m >= 6, 4(m+1) <= x`) -/

noncomputable def gapRatio (x : ℝ) (m : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 m, Real.exp (x * (Real.log k - Real.log ((m + 1 : ℕ) : ℝ))) *
    (Real.log ((m + 1 : ℕ) : ℝ) - Real.log k) ^ 2) /
  ((∑ k ∈ Finset.Icc 1 m, Real.exp (x * (Real.log k - Real.log ((m + 1 : ℕ) : ℝ)))) + 1 / 2)

lemma exp_log_sub_eq_rpow (x : ℝ) (k N : ℕ) (hk : 0 < k) (hN : 0 < N) :
    Real.exp (x * (Real.log (k : ℝ) - Real.log (N : ℝ))) = ((k : ℝ) / (N : ℝ)) ^ x := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.rpow_def_of_pos (div_pos hk0 hN0), Real.log_div hk0.ne' hN0.ne', mul_comm]

lemma gapRatio_step_0 (x : ℝ) : gapRatio x 0 ≤ gapRatio x 1 := by
  dsimp only [gapRatio]
  simp only [Finset.Icc_eq_empty (by decide : ¬ (1 ≤ 0)), Finset.sum_empty, zero_div]
  apply div_nonneg
  · exact sum_nonneg fun k _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  · rw [sum_Icc_1_1]; positivity

lemma rpow_antitone_of_le_one (q a b : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hab : a ≤ b) :
    q ^ b ≤ q ^ a := by
  rw [Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hq0]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hab (Real.log_nonpos hq0.le hq1))

lemma rpow_monotone_of_one_le (q a b : ℝ) (hq1 : 1 ≤ q) (hab : a ≤ b) :
    q ^ a ≤ q ^ b := by
  have hq0 : 0 < q := by linarith
  rw [Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hq0]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab (Real.log_nonneg hq1))

lemma gapRatio_step_1 (x : ℝ) (hx : 9 / 2 ≤ x) : gapRatio x 1 ≤ gapRatio x 2 := by
  dsimp only [gapRatio]
  rw [sum_Icc_1_1, sum_Icc_1_1, sum_Icc_1_2, sum_Icc_1_2]
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have he12 := exp_log_sub_eq_rpow x 1 2 (by norm_num) (by norm_num)
  have he13 := exp_log_sub_eq_rpow x 1 3 (by norm_num) (by norm_num)
  have he23 := exp_log_sub_eq_rpow x 2 3 (by norm_num) (by norm_num)
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at he12 he13 he23
  rw [he12, he13, he23]; simp only [Real.log_one, sub_zero]
  have hD1 : 0 < (1 / 2 : ℝ) ^ x + 1 / 2 := by positivity
  have hD2 : 0 < (1 / 3 : ℝ) ^ x + (2 / 3 : ℝ) ^ x + 1 / 2 := by positivity
  rw [div_le_div_iff₀ hD1 hD2]
  have h23pos : 0 < (2 / 3 : ℝ) ^ x := by positivity
  suffices h : (3 / 4 : ℝ) ^ x * Real.log 2 ^ 2 * ((1 / 3 : ℝ) ^ x + (2 / 3 : ℝ) ^ x + 1 / 2) ≤
      ((1 / 2 : ℝ) ^ x * Real.log 3 ^ 2 + (Real.log 3 - Real.log 2) ^ 2) * ((1 / 2 : ℝ) ^ x + 1 / 2) by
    have hm := mul_le_mul_of_nonneg_left h h23pos.le
    have hq1 : (2 / 3 : ℝ) ^ x * (3 / 4 : ℝ) ^ x = (1 / 2 : ℝ) ^ x := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hq2 : (2 / 3 : ℝ) ^ x * (1 / 2 : ℝ) ^ x = (1 / 3 : ℝ) ^ x := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hL_eq : (2 / 3 : ℝ) ^ x * ((3 / 4 : ℝ) ^ x * Real.log 2 ^ 2 * ((1 / 3 : ℝ) ^ x + (2 / 3 : ℝ) ^ x + 1 / 2)) =
        (1 / 2 : ℝ) ^ x * Real.log 2 ^ 2 * ((1 / 3 : ℝ) ^ x + (2 / 3 : ℝ) ^ x + 1 / 2) := by
      calc
        _ = ((2 / 3 : ℝ) ^ x * (3 / 4 : ℝ) ^ x) * Real.log 2 ^ 2 * ((1 / 3 : ℝ) ^ x + (2 / 3 : ℝ) ^ x + 1 / 2) := by ring
        _ = _ := by rw [hq1]
    have hR_eq : (2 / 3 : ℝ) ^ x * (((1 / 2 : ℝ) ^ x * Real.log 3 ^ 2 + (Real.log 3 - Real.log 2) ^ 2) * ((1 / 2 : ℝ) ^ x + 1 / 2)) =
        ((1 / 3 : ℝ) ^ x * Real.log 3 ^ 2 + (2 / 3 : ℝ) ^ x * (Real.log 3 - Real.log 2) ^ 2) * ((1 / 2 : ℝ) ^ x + 1 / 2) := by
      calc
        _ = (((2 / 3 : ℝ) ^ x * (1 / 2 : ℝ) ^ x) * Real.log 3 ^ 2 + (2 / 3 : ℝ) ^ x * (Real.log 3 - Real.log 2) ^ 2) * ((1 / 2 : ℝ) ^ x + 1 / 2) := by ring
        _ = _ := by rw [hq2]
    linarith [hm, hL_eq, hR_eq]
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have hl2_sq : Real.log 2 ^ 2 ≤ (13863 / 20000 : ℝ) ^ 2 := by nlinarith
  have hl3_sq : (5493 / 5000 : ℝ) ^ 2 ≤ Real.log 3 ^ 2 := by nlinarith
  have hl32_sq : (5493 / 5000 - 13863 / 20000 : ℝ) ^ 2 ≤ (Real.log 3 - Real.log 2) ^ 2 := by nlinarith
  by_cases hx5 : 5 ≤ x
  · have h34 : (3 / 4 : ℝ) ^ x ≤ (3 / 4 : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast]; exact rpow_antitone_of_le_one (3 / 4) 5 x (by norm_num) (by norm_num) (by linarith)
    have h23 : (2 / 3 : ℝ) ^ x ≤ (2 / 3 : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast]; exact rpow_antitone_of_le_one (2 / 3) 5 x (by norm_num) (by norm_num) (by linarith)
    have h13 : (1 / 3 : ℝ) ^ x ≤ (1 / 3 : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast]; exact rpow_antitone_of_le_one (1 / 3) 5 x (by norm_num) (by norm_num) (by linarith)
    have hL : (3 / 4 : ℝ) ^ x * Real.log 2 ^ 2 * ((1 / 3 : ℝ) ^ x + (2 / 3 : ℝ) ^ x + 1 / 2) ≤
        (3 / 4 : ℝ) ^ 5 * (13863 / 20000 : ℝ) ^ 2 * ((1 / 3 : ℝ) ^ 5 + (2 / 3 : ℝ) ^ 5 + 1 / 2) := by
      have : 0 ≤ (1 / 3 : ℝ) ^ x + (2 / 3 : ℝ) ^ x + 1 / 2 := by positivity
      gcongr
    have hR : (5493 / 5000 - 13863 / 20000 : ℝ) ^ 2 * (1 / 2 : ℝ) ≤
        ((1 / 2 : ℝ) ^ x * Real.log 3 ^ 2 + (Real.log 3 - Real.log 2) ^ 2) * ((1 / 2 : ℝ) ^ x + 1 / 2) := by
      have hp1 : 0 ≤ (1 / 2 : ℝ) ^ x * Real.log 3 ^ 2 := by positivity
      have hp2 : 0 ≤ (1 / 2 : ℝ) ^ x := by positivity
      nlinarith
    have hnum : (3 / 4 : ℝ) ^ 5 * (13863 / 20000 : ℝ) ^ 2 * ((1 / 3 : ℝ) ^ 5 + (2 / 3 : ℝ) ^ 5 + 1 / 2) ≤
        (5493 / 5000 - 13863 / 20000 : ℝ) ^ 2 * (1 / 2 : ℝ) := by norm_num
    linarith
  · have hx5' : x ≤ 5 := le_of_not_ge hx5
    have h34 : (3 / 4 : ℝ) ^ x ≤ (2741 / 10000 : ℝ) := by
      have h1 := rpow_antitone_of_le_one (3 / 4) (18 / 4) x (by norm_num) (by norm_num) (by linarith)
      exact h1.trans (rpow_quarter_le (3 / 4) (2741 / 10000) 18 (by norm_num) (by norm_num) (by norm_num))
    have h23 : (2 / 3 : ℝ) ^ x ≤ (1613 / 10000 : ℝ) := by
      have h1 := rpow_antitone_of_le_one (2 / 3) (18 / 4) x (by norm_num) (by norm_num) (by linarith)
      exact h1.trans (rpow_quarter_le (2 / 3) (1613 / 10000) 18 (by norm_num) (by norm_num) (by norm_num))
    have h13 : (1 / 3 : ℝ) ^ x ≤ (72 / 10000 : ℝ) := by
      have h1 := rpow_antitone_of_le_one (1 / 3) (18 / 4) x (by norm_num) (by norm_num) (by linarith)
      exact h1.trans (rpow_quarter_le (1 / 3) (72 / 10000) 18 (by norm_num) (by norm_num) (by norm_num))
    have h12 : (1 / 2 : ℝ) ^ (5 : ℕ) ≤ (1 / 2 : ℝ) ^ x := by
      rw [← Real.rpow_natCast]; exact rpow_antitone_of_le_one (1 / 2) x 5 (by norm_num) (by norm_num) (by linarith)
    have hL : (3 / 4 : ℝ) ^ x * Real.log 2 ^ 2 * ((1 / 3 : ℝ) ^ x + (2 / 3 : ℝ) ^ x + 1 / 2) ≤
        (2741 / 10000 : ℝ) * (13863 / 20000 : ℝ) ^ 2 * (72 / 10000 + 1613 / 10000 + 1 / 2) := by
      have : 0 ≤ (1 / 3 : ℝ) ^ x + (2 / 3 : ℝ) ^ x + 1 / 2 := by positivity
      gcongr
    have hR : ((1 / 2 : ℝ) ^ 5 * (5493 / 5000 : ℝ) ^ 2 + (5493 / 5000 - 13863 / 20000 : ℝ) ^ 2) *
        ((1 / 2 : ℝ) ^ 5 + 1 / 2) ≤
        ((1 / 2 : ℝ) ^ x * Real.log 3 ^ 2 + (Real.log 3 - Real.log 2) ^ 2) * ((1 / 2 : ℝ) ^ x + 1 / 2) := by
      gcongr
    have hnum : (2741 / 10000 : ℝ) * (13863 / 20000 : ℝ) ^ 2 * (72 / 10000 + 1613 / 10000 + 1 / 2) ≤
        ((1 / 2 : ℝ) ^ 5 * (5493 / 5000 : ℝ) ^ 2 + (5493 / 5000 - 13863 / 20000 : ℝ) ^ 2) *
        ((1 / 2 : ℝ) ^ 5 + 1 / 2) := by norm_num
    linarith

lemma gapRatio_step_2_Icc (x : ℝ) (na nb : ℕ) (hlo : (na : ℝ) / 4 ≤ x) (hhi : x ≤ (nb : ℝ) / 4)
    (r12_hi r34_hi r14_hi r23_lo r13_lo r98_lo r34_lo r38_lo : ℝ)
    (hr0 : 0 ≤ r12_hi ∧ 0 ≤ r34_hi ∧ 0 ≤ r14_hi ∧ 0 ≤ r23_lo ∧ 0 ≤ r13_lo ∧ 0 ≤ r98_lo ∧ 0 ≤ r34_lo ∧ 0 ≤ r38_lo)
    (h12h : (1 / 2 : ℝ) ^ na ≤ r12_hi ^ 4)
    (h34h : (3 / 4 : ℝ) ^ na ≤ r34_hi ^ 4)
    (h14h : (1 / 4 : ℝ) ^ na ≤ r14_hi ^ 4)
    (h23l : r23_lo ^ 4 ≤ (2 / 3 : ℝ) ^ nb)
    (h13l : r13_lo ^ 4 ≤ (1 / 3 : ℝ) ^ nb)
    (h98l : r98_lo ^ 4 ≤ (9 / 8 : ℝ) ^ na)
    (h34l : r34_lo ^ 4 ≤ (3 / 4 : ℝ) ^ nb)
    (h38l : r38_lo ^ 4 ≤ (3 / 8 : ℝ) ^ nb)
    (hcert : ((54931 / 50000 - 34657 / 50000 : ℝ) ^ 2 + r12_hi * (54931 / 50000 : ℝ) ^ 2) *
        (1 / 2 + r34_hi + r12_hi + r14_hi) ≤
      (1 / 2 + r23_lo + r13_lo) *
        (r98_lo * (2 * 34657 / 50000 - 54931 / 50000 : ℝ) ^ 2 +
          r34_lo * (34657 / 50000 : ℝ) ^ 2 + r38_lo * (2 * 34657 / 50000 : ℝ) ^ 2)) :
    gapRatio x 2 ≤ gapRatio x 3 := by
  dsimp only [gapRatio]
  rw [sum_Icc_1_2, sum_Icc_1_2, sum_Icc_1_3, sum_Icc_1_3]
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have he13 := exp_log_sub_eq_rpow x 1 3 (by norm_num) (by norm_num)
  have he23 := exp_log_sub_eq_rpow x 2 3 (by norm_num) (by norm_num)
  have he14 := exp_log_sub_eq_rpow x 1 4 (by norm_num) (by norm_num)
  have he24 := exp_log_sub_eq_rpow x 2 4 (by norm_num) (by norm_num)
  have he34 := exp_log_sub_eq_rpow x 3 4 (by norm_num) (by norm_num)
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at he13 he23 he14 he24 he34
  rw [he13, he23, he14, he24, he34]; simp only [Real.log_one, sub_zero]
  have hD2 : 0 < (1 / 3 : ℝ) ^ x + (2 / 3 : ℝ) ^ x + 1 / 2 := by positivity
  have hD3 : 0 < (1 / 4 : ℝ) ^ x + (1 / 2 : ℝ) ^ x + (3 / 4 : ℝ) ^ x + 1 / 2 := by positivity
  rw [div_le_div_iff₀ hD2 hD3]
  have h23pos : 0 < (2 / 3 : ℝ) ^ x := by positivity
  suffices h : ((Real.log 3 - Real.log 2) ^ 2 + (1 / 2 : ℝ) ^ x * Real.log 3 ^ 2) *
      (1 / 2 + (3 / 4 : ℝ) ^ x + (1 / 2 : ℝ) ^ x + (1 / 4 : ℝ) ^ x) ≤
      (1 / 2 + (2 / 3 : ℝ) ^ x + (1 / 3 : ℝ) ^ x) *
      ((9 / 8 : ℝ) ^ x * (Real.log 4 - Real.log 3) ^ 2 +
        (3 / 4 : ℝ) ^ x * (Real.log 4 - Real.log 2) ^ 2 +
        (3 / 8 : ℝ) ^ x * Real.log 4 ^ 2) by
    have hm := mul_le_mul_of_nonneg_left h h23pos.le
    have hq1 : (2 / 3 : ℝ) ^ x * (1 / 2 : ℝ) ^ x = (1 / 3 : ℝ) ^ x := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hq2 : (2 / 3 : ℝ) ^ x * (9 / 8 : ℝ) ^ x = (3 / 4 : ℝ) ^ x := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hq3 : (2 / 3 : ℝ) ^ x * (3 / 4 : ℝ) ^ x = (1 / 2 : ℝ) ^ x := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hq4 : (2 / 3 : ℝ) ^ x * (3 / 8 : ℝ) ^ x = (1 / 4 : ℝ) ^ x := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hL_eq : (2 / 3 : ℝ) ^ x * (((Real.log 3 - Real.log 2) ^ 2 + (1 / 2 : ℝ) ^ x * Real.log 3 ^ 2) *
          (1 / 2 + (3 / 4 : ℝ) ^ x + (1 / 2 : ℝ) ^ x + (1 / 4 : ℝ) ^ x)) =
        ((1 / 3 : ℝ) ^ x * Real.log 3 ^ 2 + (2 / 3 : ℝ) ^ x * (Real.log 3 - Real.log 2) ^ 2) *
          ((1 / 4 : ℝ) ^ x + (1 / 2 : ℝ) ^ x + (3 / 4 : ℝ) ^ x + 1 / 2) := by
      calc
        _ = (((2 / 3 : ℝ) ^ x * (1 / 2 : ℝ) ^ x) * Real.log 3 ^ 2 + (2 / 3 : ℝ) ^ x * (Real.log 3 - Real.log 2) ^ 2) *
              ((1 / 4 : ℝ) ^ x + (1 / 2 : ℝ) ^ x + (3 / 4 : ℝ) ^ x + 1 / 2) := by ring
        _ = _ := by rw [hq1]
    have hR_eq : (2 / 3 : ℝ) ^ x * ((1 / 2 + (2 / 3 : ℝ) ^ x + (1 / 3 : ℝ) ^ x) *
          ((9 / 8 : ℝ) ^ x * (Real.log 4 - Real.log 3) ^ 2 +
            (3 / 4 : ℝ) ^ x * (Real.log 4 - Real.log 2) ^ 2 +
            (3 / 8 : ℝ) ^ x * Real.log 4 ^ 2)) =
        ((1 / 4 : ℝ) ^ x * Real.log 4 ^ 2 + (1 / 2 : ℝ) ^ x * (Real.log 4 - Real.log 2) ^ 2 +
          (3 / 4 : ℝ) ^ x * (Real.log 4 - Real.log 3) ^ 2) *
          ((1 / 3 : ℝ) ^ x + (2 / 3 : ℝ) ^ x + 1 / 2) := by
      calc
        _ = (((2 / 3 : ℝ) ^ x * (3 / 8 : ℝ) ^ x) * Real.log 4 ^ 2 +
              ((2 / 3 : ℝ) ^ x * (3 / 4 : ℝ) ^ x) * (Real.log 4 - Real.log 2) ^ 2 +
              ((2 / 3 : ℝ) ^ x * (9 / 8 : ℝ) ^ x) * (Real.log 4 - Real.log 3) ^ 2) *
              ((1 / 3 : ℝ) ^ x + (2 / 3 : ℝ) ^ x + 1 / 2) := by ring
        _ = _ := by rw [hq4, hq3, hq2]
    linarith [hm, hL_eq, hR_eq]
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  rw [hl4]
  have p12h : (1 / 2 : ℝ) ^ x ≤ r12_hi :=
    (rpow_antitone_of_le_one (1 / 2) ((na : ℝ) / 4) x (by norm_num) (by norm_num) hlo).trans
      (rpow_quarter_le (1 / 2) r12_hi na (by norm_num) hr0.1 h12h)
  have p34h : (3 / 4 : ℝ) ^ x ≤ r34_hi :=
    (rpow_antitone_of_le_one (3 / 4) ((na : ℝ) / 4) x (by norm_num) (by norm_num) hlo).trans
      (rpow_quarter_le (3 / 4) r34_hi na (by norm_num) hr0.2.1 h34h)
  have p14h : (1 / 4 : ℝ) ^ x ≤ r14_hi :=
    (rpow_antitone_of_le_one (1 / 4) ((na : ℝ) / 4) x (by norm_num) (by norm_num) hlo).trans
      (rpow_quarter_le (1 / 4) r14_hi na (by norm_num) hr0.2.2.1 h14h)
  have p23l : r23_lo ≤ (2 / 3 : ℝ) ^ x :=
    (le_rpow_quarter (2 / 3) r23_lo nb (by norm_num) hr0.2.2.2.1 h23l).trans
      (rpow_antitone_of_le_one (2 / 3) x ((nb : ℝ) / 4) (by norm_num) (by norm_num) hhi)
  have p13l : r13_lo ≤ (1 / 3 : ℝ) ^ x :=
    (le_rpow_quarter (1 / 3) r13_lo nb (by norm_num) hr0.2.2.2.2.1 h13l).trans
      (rpow_antitone_of_le_one (1 / 3) x ((nb : ℝ) / 4) (by norm_num) (by norm_num) hhi)
  have p98l : r98_lo ≤ (9 / 8 : ℝ) ^ x :=
    (le_rpow_quarter (9 / 8) r98_lo na (by norm_num) hr0.2.2.2.2.2.1 h98l).trans
      (rpow_monotone_of_one_le (9 / 8) ((na : ℝ) / 4) x (by norm_num) hlo)
  have p34l : r34_lo ≤ (3 / 4 : ℝ) ^ x :=
    (le_rpow_quarter (3 / 4) r34_lo nb (by norm_num) hr0.2.2.2.2.2.2.1 h34l).trans
      (rpow_antitone_of_le_one (3 / 4) x ((nb : ℝ) / 4) (by norm_num) (by norm_num) hhi)
  have p38l : r38_lo ≤ (3 / 8 : ℝ) ^ x :=
    (le_rpow_quarter (3 / 8) r38_lo nb (by norm_num) hr0.2.2.2.2.2.2.2 h38l).trans
      (rpow_antitone_of_le_one (3 / 8) x ((nb : ℝ) / 4) (by norm_num) (by norm_num) hhi)
  have ha1 : (Real.log 3 - Real.log 2) ^ 2 ≤ (54931 / 50000 - 34657 / 50000 : ℝ) ^ 2 := by nlinarith only [h2, h3]
  have ha2 : Real.log 3 ^ 2 ≤ (54931 / 50000 : ℝ) ^ 2 := by nlinarith only [h3]
  have hb1 : (2 * 34657 / 50000 - 54931 / 50000 : ℝ) ^ 2 ≤ (2 * Real.log 2 - Real.log 3) ^ 2 := by nlinarith only [h2, h3]
  have hb2 : (34657 / 50000 : ℝ) ^ 2 ≤ (2 * Real.log 2 - Real.log 2) ^ 2 := by nlinarith only [h2]
  have hb3 : (2 * 34657 / 50000 : ℝ) ^ 2 ≤ (2 * Real.log 2) ^ 2 := by nlinarith only [h2]
  have hL : ((Real.log 3 - Real.log 2) ^ 2 + (1 / 2 : ℝ) ^ x * Real.log 3 ^ 2) *
      (1 / 2 + (3 / 4 : ℝ) ^ x + (1 / 2 : ℝ) ^ x + (1 / 4 : ℝ) ^ x) ≤
      ((54931 / 50000 - 34657 / 50000 : ℝ) ^ 2 + r12_hi * (54931 / 50000 : ℝ) ^ 2) *
      (1 / 2 + r34_hi + r12_hi + r14_hi) := by
    have := hr0.1
    have : 0 ≤ (Real.log 3 - Real.log 2) ^ 2 + (1 / 2 : ℝ) ^ x * Real.log 3 ^ 2 := by positivity
    have : 0 ≤ 1 / 2 + (3 / 4 : ℝ) ^ x + (1 / 2 : ℝ) ^ x + (1 / 4 : ℝ) ^ x := by positivity
    gcongr
  have hR : (1 / 2 + r23_lo + r13_lo) *
      (r98_lo * (2 * 34657 / 50000 - 54931 / 50000 : ℝ) ^ 2 +
        r34_lo * (34657 / 50000 : ℝ) ^ 2 + r38_lo * (2 * 34657 / 50000 : ℝ) ^ 2) ≤
      (1 / 2 + (2 / 3 : ℝ) ^ x + (1 / 3 : ℝ) ^ x) *
      ((9 / 8 : ℝ) ^ x * (2 * Real.log 2 - Real.log 3) ^ 2 +
        (3 / 4 : ℝ) ^ x * (2 * Real.log 2 - Real.log 2) ^ 2 +
        (3 / 8 : ℝ) ^ x * (2 * Real.log 2) ^ 2) := by
    have : 0 ≤ r98_lo * (2 * 34657 / 50000 - 54931 / 50000 : ℝ) ^ 2 +
        r34_lo * (34657 / 50000 : ℝ) ^ 2 + r38_lo * (2 * 34657 / 50000 : ℝ) ^ 2 := by
      have := hr0.2.2.2.2.2.1; have := hr0.2.2.2.2.2.2.1; have := hr0.2.2.2.2.2.2.2; positivity
    have : 0 ≤ 1 / 2 + r23_lo + r13_lo := by
      have := hr0.2.2.2.1; have := hr0.2.2.2.2.1; positivity
    gcongr
  linarith only [hL, hR, hcert]


lemma gapRatio_step_2 (x : ℝ) (hx : 9 / 2 ≤ x) : gapRatio x 2 ≤ gapRatio x 3 := by
  by_cases h10 : 10 ≤ x
  · dsimp only [gapRatio]
    rw [sum_Icc_1_2, sum_Icc_1_2, sum_Icc_1_3, sum_Icc_1_3]
    norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have he13 := exp_log_sub_eq_rpow x 1 3 (by norm_num) (by norm_num)
    have he23 := exp_log_sub_eq_rpow x 2 3 (by norm_num) (by norm_num)
    have he14 := exp_log_sub_eq_rpow x 1 4 (by norm_num) (by norm_num)
    have he24 := exp_log_sub_eq_rpow x 2 4 (by norm_num) (by norm_num)
    have he34 := exp_log_sub_eq_rpow x 3 4 (by norm_num) (by norm_num)
    norm_num only [Nat.cast_one, Nat.cast_ofNat] at he13 he23 he14 he24 he34
    rw [he13, he23, he14, he24, he34]; simp only [Real.log_one, sub_zero]
    have hD2 : 0 < (1 / 3 : ℝ) ^ x + (2 / 3 : ℝ) ^ x + 1 / 2 := by positivity
    have hD3 : 0 < (1 / 4 : ℝ) ^ x + (1 / 2 : ℝ) ^ x + (3 / 4 : ℝ) ^ x + 1 / 2 := by positivity
    rw [div_le_div_iff₀ hD2 hD3]
    have h23pos : 0 < (2 / 3 : ℝ) ^ x := by positivity
    suffices h : ((Real.log 3 - Real.log 2) ^ 2 + (1 / 2 : ℝ) ^ x * Real.log 3 ^ 2) *
        (1 / 2 + (3 / 4 : ℝ) ^ x + (1 / 2 : ℝ) ^ x + (1 / 4 : ℝ) ^ x) ≤
        (1 / 2) * ((9 / 8 : ℝ) ^ x * (Real.log 4 - Real.log 3) ^ 2) by
      have hm := mul_le_mul_of_nonneg_left h h23pos.le
      have hq1 : (2 / 3 : ℝ) ^ x * (1 / 2 : ℝ) ^ x = (1 / 3 : ℝ) ^ x := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have hq2 : (2 / 3 : ℝ) ^ x * (9 / 8 : ℝ) ^ x = (3 / 4 : ℝ) ^ x := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have hp1 : 0 ≤ (1 / 4 : ℝ) ^ x * Real.log 4 ^ 2 := by positivity
      have hp2 : 0 ≤ (1 / 2 : ℝ) ^ x * (Real.log 4 - Real.log 2) ^ 2 := by positivity
      have hp3 : 0 ≤ (1 / 3 : ℝ) ^ x + (2 / 3 : ℝ) ^ x := by positivity
      have hp4 : 0 ≤ (3 / 4 : ℝ) ^ x * (Real.log 4 - Real.log 3) ^ 2 := by positivity
      have hL_eq : (2 / 3 : ℝ) ^ x * (((Real.log 3 - Real.log 2) ^ 2 + (1 / 2 : ℝ) ^ x * Real.log 3 ^ 2) *
            (1 / 2 + (3 / 4 : ℝ) ^ x + (1 / 2 : ℝ) ^ x + (1 / 4 : ℝ) ^ x)) =
          ((1 / 3 : ℝ) ^ x * Real.log 3 ^ 2 + (2 / 3 : ℝ) ^ x * (Real.log 3 - Real.log 2) ^ 2) *
            ((1 / 4 : ℝ) ^ x + (1 / 2 : ℝ) ^ x + (3 / 4 : ℝ) ^ x + 1 / 2) := by
        calc
          _ = (((2 / 3 : ℝ) ^ x * (1 / 2 : ℝ) ^ x) * Real.log 3 ^ 2 + (2 / 3 : ℝ) ^ x * (Real.log 3 - Real.log 2) ^ 2) *
                ((1 / 4 : ℝ) ^ x + (1 / 2 : ℝ) ^ x + (3 / 4 : ℝ) ^ x + 1 / 2) := by ring
          _ = _ := by rw [hq1]
      have hR_eq : (2 / 3 : ℝ) ^ x * (1 / 2 * ((9 / 8 : ℝ) ^ x * (Real.log 4 - Real.log 3) ^ 2)) =
          ((3 / 4 : ℝ) ^ x * (Real.log 4 - Real.log 3) ^ 2) * (1 / 2) := by
        calc
          _ = (((2 / 3 : ℝ) ^ x * (9 / 8 : ℝ) ^ x) * (Real.log 4 - Real.log 3) ^ 2) * (1 / 2) := by ring
          _ = _ := by rw [hq2]
      have hR_le : ((3 / 4 : ℝ) ^ x * (Real.log 4 - Real.log 3) ^ 2) * (1 / 2) ≤
          ((1 / 4 : ℝ) ^ x * Real.log 4 ^ 2 + (1 / 2 : ℝ) ^ x * (Real.log 4 - Real.log 2) ^ 2 +
            (3 / 4 : ℝ) ^ x * (Real.log 4 - Real.log 3) ^ 2) *
            ((1 / 3 : ℝ) ^ x + (2 / 3 : ℝ) ^ x + 1 / 2) := by
        have h1 : (3 / 4 : ℝ) ^ x * (Real.log 4 - Real.log 3) ^ 2 ≤
            (1 / 4 : ℝ) ^ x * Real.log 4 ^ 2 + (1 / 2 : ℝ) ^ x * (Real.log 4 - Real.log 2) ^ 2 +
              (3 / 4 : ℝ) ^ x * (Real.log 4 - Real.log 3) ^ 2 := by linarith [hp1, hp2]
        have h2 : (1 / 2 : ℝ) ≤ (1 / 3 : ℝ) ^ x + (2 / 3 : ℝ) ^ x + 1 / 2 := by linarith [hp3]
        exact mul_le_mul h1 h2 (by norm_num) (by linarith [hp1, hp2, hp4])
      linarith [hm, hL_eq, hR_eq, hR_le]
    have h2 := log_two_bounds
    have h3 := log_three_bounds
    have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    rw [hl4]
    have p12 : (1 / 2 : ℝ) ^ x ≤ (1 / 2 : ℝ) ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast]; exact rpow_antitone_of_le_one (1 / 2) 10 x (by norm_num) (by norm_num) (by linarith)
    have p34 : (3 / 4 : ℝ) ^ x ≤ (3 / 4 : ℝ) ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast]; exact rpow_antitone_of_le_one (3 / 4) 10 x (by norm_num) (by norm_num) (by linarith)
    have p14 : (1 / 4 : ℝ) ^ x ≤ (1 / 4 : ℝ) ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast]; exact rpow_antitone_of_le_one (1 / 4) 10 x (by norm_num) (by norm_num) (by linarith)
    have p98 : (9 / 8 : ℝ) ^ (10 : ℕ) ≤ (9 / 8 : ℝ) ^ x := by
      rw [← Real.rpow_natCast]; exact rpow_monotone_of_one_le (9 / 8) 10 x (by norm_num) (by linarith)
    have ha1 : (Real.log 3 - Real.log 2) ^ 2 ≤ (54931 / 50000 - 34657 / 50000 : ℝ) ^ 2 := by nlinarith
    have ha2 : Real.log 3 ^ 2 ≤ (54931 / 50000 : ℝ) ^ 2 := by nlinarith
    have hb1 : (2 * 34657 / 50000 - 54931 / 50000 : ℝ) ^ 2 ≤ (2 * Real.log 2 - Real.log 3) ^ 2 := by nlinarith
    have hL : ((Real.log 3 - Real.log 2) ^ 2 + (1 / 2 : ℝ) ^ x * Real.log 3 ^ 2) *
        (1 / 2 + (3 / 4 : ℝ) ^ x + (1 / 2 : ℝ) ^ x + (1 / 4 : ℝ) ^ x) ≤
        ((54931 / 50000 - 34657 / 50000 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 10 * (54931 / 50000 : ℝ) ^ 2) *
        (1 / 2 + (3 / 4 : ℝ) ^ 10 + (1 / 2 : ℝ) ^ 10 + (1 / 4 : ℝ) ^ 10) := by
      have : 0 ≤ (Real.log 3 - Real.log 2) ^ 2 + (1 / 2 : ℝ) ^ x * Real.log 3 ^ 2 := by positivity
      have : 0 ≤ 1 / 2 + (3 / 4 : ℝ) ^ x + (1 / 2 : ℝ) ^ x + (1 / 4 : ℝ) ^ x := by positivity
      gcongr
    have hR : (1 / 2 : ℝ) * ((9 / 8 : ℝ) ^ 10 * (2 * 34657 / 50000 - 54931 / 50000 : ℝ) ^ 2) ≤
        (1 / 2 : ℝ) * ((9 / 8 : ℝ) ^ x * (2 * Real.log 2 - Real.log 3) ^ 2) := by
      gcongr
    have hnum : ((54931 / 50000 - 34657 / 50000 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 10 * (54931 / 50000 : ℝ) ^ 2) *
        (1 / 2 + (3 / 4 : ℝ) ^ 10 + (1 / 2 : ℝ) ^ 10 + (1 / 4 : ℝ) ^ 10) ≤
        (1 / 2 : ℝ) * ((9 / 8 : ℝ) ^ 10 * (2 * 34657 / 50000 - 54931 / 50000 : ℝ) ^ 2) := by norm_num
    linarith

  · by_cases hb0 : x ≤ (19 : ℝ) / 4
    · exact gapRatio_step_2_Icc x 18 19 (by push_cast; linarith) (by push_cast; linarith) (221 / 5000 : ℝ) (2741 / 10000 : ℝ) (1 / 500 : ℝ) (1457 / 10000 : ℝ) (27 / 5000 : ℝ) (16989 / 10000 : ℝ) (51 / 200 : ℝ) (47 / 5000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · by_cases hb1 : x ≤ (20 : ℝ) / 4
      · exact gapRatio_step_2_Icc x 19 20 (by push_cast; linarith) (by push_cast; linarith) (93 / 2500 : ℝ) (2551 / 10000 : ℝ) (7 / 5000 : ℝ) (329 / 2500 : ℝ) (41 / 10000 : ℝ) (17497 / 10000 : ℝ) (2373 / 10000 : ℝ) (37 / 5000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · by_cases hb2 : x ≤ (21 : ℝ) / 4
        · exact gapRatio_step_2_Icc x 20 21 (by push_cast; linarith) (by push_cast; linarith) (313 / 10000 : ℝ) (1187 / 5000 : ℝ) (1 / 1000 : ℝ) (1189 / 10000 : ℝ) (31 / 10000 : ℝ) (901 / 500 : ℝ) (138 / 625 : ℝ) (29 / 5000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · by_cases hb3 : x ≤ (22 : ℝ) / 4
          · exact gapRatio_step_2_Icc x 21 22 (by push_cast; linarith) (by push_cast; linarith) (263 / 10000 : ℝ) (2209 / 10000 : ℝ) (7 / 10000 : ℝ) (43 / 400 : ℝ) (23 / 10000 : ℝ) (9279 / 5000 : ℝ) (411 / 2000 : ℝ) (9 / 2000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · by_cases hb4 : x ≤ (24 : ℝ) / 4
            · exact gapRatio_step_2_Icc x 22 24 (by push_cast; linarith) (by push_cast; linarith) (221 / 10000 : ℝ) (257 / 1250 : ℝ) (1 / 2000 : ℝ) (877 / 10000 : ℝ) (13 / 10000 : ℝ) (19113 / 10000 : ℝ) (1779 / 10000 : ℝ) (27 / 10000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · by_cases hb5 : x ≤ (26 : ℝ) / 4
              · exact gapRatio_step_2_Icc x 24 26 (by push_cast; linarith) (by push_cast; linarith) (157 / 10000 : ℝ) (89 / 500 : ℝ) (3 / 10000 : ℝ) (179 / 2500 : ℝ) (7 / 10000 : ℝ) (1267 / 625 : ℝ) (1541 / 10000 : ℝ) (17 / 10000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              · by_cases hb6 : x ≤ (28 : ℝ) / 4
                · exact gapRatio_step_2_Icc x 26 28 (by push_cast; linarith) (by push_cast; linarith) (111 / 10000 : ℝ) (771 / 5000 : ℝ) (1 / 5000 : ℝ) (117 / 2000 : ℝ) (1 / 2500 : ℝ) (10751 / 5000 : ℝ) (667 / 5000 : ℝ) (1 / 1000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                · by_cases hb7 : x ≤ (32 : ℝ) / 4
                  · exact gapRatio_step_2_Icc x 28 32 (by push_cast; linarith) (by push_cast; linarith) (79 / 10000 : ℝ) (267 / 2000 : ℝ) (1 / 10000 : ℝ) (39 / 1000 : ℝ) (1 / 10000 : ℝ) (11403 / 5000 : ℝ) (1001 / 10000 : ℝ) (3 / 10000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  · exact gapRatio_step_2_Icc x 32 40 (by push_cast; linarith) (by push_cast; linarith) (1 / 250 : ℝ) (501 / 5000 : ℝ) (1 / 10000 : ℝ) (173 / 10000 : ℝ) (0 : ℝ) (25657 / 10000 : ℝ) (563 / 10000 : ℝ) (0 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma gapRatio_step_large_single (m x0 : ℕ) (hm : 1 ≤ m) (x : ℝ) (hx : (x0 : ℝ) ≤ x)
    (hbound : (∑ k ∈ Icc 1 m, ((k * (m + 2) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) ^ x0 *
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log k) ^ 2) *
      ((∑ j ∈ Icc 1 (m + 1), ((j : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ x0) + 1 / 2) ≤
      (1 / 2) * (Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) ^ 2) :
    gapRatio x m ≤ gapRatio x (m + 1) := by
  dsimp only [gapRatio]
  have hDm : 0 < (∑ k ∈ Icc 1 m, Real.exp (x * (Real.log k - Real.log ((m + 1 : ℕ) : ℝ)))) + 1 / 2 :=
    by linarith [sum_nonneg (s := Icc 1 m) fun k _ => Real.exp_nonneg (x * (Real.log k - Real.log ((m + 1 : ℕ) : ℝ)))]
  have hDm1 : 0 < (∑ k ∈ Icc 1 (m + 1), Real.exp (x * (Real.log k - Real.log ((m + 1 + 1 : ℕ) : ℝ)))) + 1 / 2 :=
    by linarith [sum_nonneg (s := Icc 1 (m + 1)) fun k _ => Real.exp_nonneg (x * (Real.log k - Real.log ((m + 1 + 1 : ℕ) : ℝ)))]
  rw [div_le_div_iff₀ hDm hDm1]
  have hqpos : 0 < (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ x := by positivity
  -- Lower bound RHS by keeping only the k = m + 1 term in U_{m+1} and 1/2 in S_m + 1/2
  have hU_lb : (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ x *
      (Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) ^ 2 ≤
      ∑ k ∈ Icc 1 (m + 1), Real.exp (x * (Real.log k - Real.log ((m + 1 + 1 : ℕ) : ℝ))) *
        (Real.log ((m + 1 + 1 : ℕ) : ℝ) - Real.log k) ^ 2 := by
    have hmem : m + 1 ∈ Finset.Icc 1 (m + 1) := mem_Icc.mpr ⟨by omega, le_refl _⟩
    have hle := Finset.single_le_sum (f := fun k : ℕ =>
      Real.exp (x * (Real.log k - Real.log ((m + 1 + 1 : ℕ) : ℝ))) *
        (Real.log ((m + 1 + 1 : ℕ) : ℝ) - Real.log k) ^ 2)
      (fun k _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) hmem
    refine le_trans ?_ hle
    rw [show m + 1 + 1 = m + 2 by omega,
      exp_log_sub_eq_rpow x (m + 1) (m + 2) (by omega) (by omega)]
  have hS_lb : (1 / 2 : ℝ) ≤
      (∑ k ∈ Icc 1 m, Real.exp (x * (Real.log k - Real.log ((m + 1 : ℕ) : ℝ)))) + 1 / 2 := by
    linarith [sum_nonneg (s := Icc 1 m) fun k _ => Real.exp_nonneg (x * (Real.log k - Real.log ((m + 1 : ℕ) : ℝ)))]
  -- Upper bound LHS by dividing by ((m+1)/(m+2))^x
  have hL1 : (∑ k ∈ Icc 1 m, Real.exp (x * (Real.log k - Real.log ((m + 1 : ℕ) : ℝ))) *
      (Real.log ((m + 1 : ℕ) : ℝ) - Real.log k) ^ 2) ≤
      (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ x *
      (∑ k ∈ Icc 1 m, ((k * (m + 2) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) ^ x0 *
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log k) ^ 2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    have hk1 : 0 < k := (mem_Icc.mp hk).1
    have hkm : k ≤ m := (mem_Icc.mp hk).2
    rw [exp_log_sub_eq_rpow x k (m + 1) hk1 (by omega)]
    have hratio : ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ x =
        (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ x *
        ((k * (m + 2) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) ^ x := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      have hm10 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm20 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at hm10 hm20 ⊢
      field_simp [hm10, hm20]
    rw [hratio, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hqpos.le
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hbase_pos : 0 < (k * (m + 2) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have : (0 : ℝ) < k := by exact_mod_cast hk1
      positivity
    have hbase_le : (k * (m + 2) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hkmR : (k : ℝ) ≤ m := by exact_mod_cast hkm
      push_cast; nlinarith
    rw [← Real.rpow_natCast ((k * (m + 2) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) x0]
    exact rpow_antitone_of_le_one _ (x0 : ℝ) x hbase_pos hbase_le hx
  have hL2 : (∑ j ∈ Icc 1 (m + 1), Real.exp (x * (Real.log j - Real.log ((m + 1 + 1 : ℕ) : ℝ)))) + 1 / 2 ≤
      (∑ j ∈ Icc 1 (m + 1), ((j : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ x0) + 1 / 2 := by
    gcongr with j hj
    have hj1 : 0 < j := (mem_Icc.mp hj).1
    have hjm : j ≤ m + 1 := (mem_Icc.mp hj).2
    rw [show m + 1 + 1 = m + 2 by omega, exp_log_sub_eq_rpow x j (m + 2) hj1 (by omega),
      ← Real.rpow_natCast]
    have hbp : 0 < (j : ℝ) / ((m + 2 : ℕ) : ℝ) := by
      have : (0 : ℝ) < j := by exact_mod_cast hj1
      positivity
    have hble : (j : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : j ≤ m + 2)
    exact rpow_antitone_of_le_one _ (x0 : ℝ) x hbp hble hx
  calc
    (∑ k ∈ Icc 1 m, Real.exp (x * (Real.log k - Real.log ((m + 1 : ℕ) : ℝ))) *
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log k) ^ 2) *
      ((∑ j ∈ Icc 1 (m + 1), Real.exp (x * (Real.log j - Real.log ((m + 1 + 1 : ℕ) : ℝ)))) + 1 / 2)
      ≤ ((((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ x *
          (∑ k ∈ Icc 1 m, ((k * (m + 2) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) ^ x0 *
            (Real.log ((m + 1 : ℕ) : ℝ) - Real.log k) ^ 2)) *
        ((∑ j ∈ Icc 1 (m + 1), ((j : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ x0) + 1 / 2) := by
          gcongr
    _ = (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ x *
        ((∑ k ∈ Icc 1 m, ((k * (m + 2) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) ^ x0 *
            (Real.log ((m + 1 : ℕ) : ℝ) - Real.log k) ^ 2) *
          ((∑ j ∈ Icc 1 (m + 1), ((j : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ x0) + 1 / 2)) := by ring
    _ ≤ (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ x *
        ((1 / 2) * (Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hbound hqpos.le
    _ = ((((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ x *
          (Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) ^ 2) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul hU_lb hS_lb (by norm_num) (by positivity)

lemma gapRatio_step_3_large (x : ℝ) (hx : 16 ≤ x) : gapRatio x 3 ≤ gapRatio x 4 := by
  refine gapRatio_step_large_single 3 16 (by omega) x (by exact_mod_cast hx) ?_
  rw [sum_Icc_1_3, sum_Icc_1_4]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [show (3 : ℝ) + 1 = 4 by norm_num, show (3 : ℝ) + 2 = 5 by norm_num, Real.log_one, sub_zero]
  have h2 := log_two_bounds; have h3 := log_three_bounds; have h5 := log_five_bounds
  have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  rw [hl4]
  have hb1 : (2 * Real.log 2) ^ 2 ≤ (2 * 13863 / 20000 : ℝ) ^ 2 := by nlinarith
  have hb2 : (2 * Real.log 2 - Real.log 2) ^ 2 ≤ (13863 / 20000 : ℝ) ^ 2 := by nlinarith
  have hb3 : (2 * Real.log 2 - Real.log 3) ^ 2 ≤ (2 * 13863 / 20000 - 5493 / 5000 : ℝ) ^ 2 := by nlinarith
  have hbr : (80471 / 50000 - 2 * 13863 / 20000 : ℝ) ^ 2 ≤ (Real.log 5 - 2 * Real.log 2) ^ 2 := by nlinarith
  have hnum : (((1 * 5 : ℝ) / 4 ^ 2) ^ 16 * (2 * 13863 / 20000 : ℝ) ^ 2 +
      ((2 * 5 : ℝ) / 4 ^ 2) ^ 16 * (13863 / 20000 : ℝ) ^ 2 +
      ((3 * 5 : ℝ) / 4 ^ 2) ^ 16 * (2 * 13863 / 20000 - 5493 / 5000 : ℝ) ^ 2) *
      (((1 : ℝ) / 5) ^ 16 + ((2 : ℝ) / 5) ^ 16 + ((3 : ℝ) / 5) ^ 16 + ((4 : ℝ) / 5) ^ 16 + 1 / 2) ≤
      (1 / 2) * (80471 / 50000 - 2 * 13863 / 20000 : ℝ) ^ 2 := by norm_num
  have hSpos : 0 ≤ ((1 : ℝ) / 5) ^ 16 + ((2 : ℝ) / 5) ^ 16 + ((3 : ℝ) / 5) ^ 16 + ((4 : ℝ) / 5) ^ 16 + 1 / 2 := by positivity
  have hL : (((1 * 5 : ℝ) / 4 ^ 2) ^ 16 * (2 * Real.log 2) ^ 2 +
      ((2 * 5 : ℝ) / 4 ^ 2) ^ 16 * (2 * Real.log 2 - Real.log 2) ^ 2 +
      ((3 * 5 : ℝ) / 4 ^ 2) ^ 16 * (2 * Real.log 2 - Real.log 3) ^ 2) ≤
      (((1 * 5 : ℝ) / 4 ^ 2) ^ 16 * (2 * 13863 / 20000 : ℝ) ^ 2 +
      ((2 * 5 : ℝ) / 4 ^ 2) ^ 16 * (13863 / 20000 : ℝ) ^ 2 +
      ((3 * 5 : ℝ) / 4 ^ 2) ^ 16 * (2 * 13863 / 20000 - 5493 / 5000 : ℝ) ^ 2) := by gcongr
  nlinarith

lemma gapRatio_step_4_large (x : ℝ) (hx : 20 ≤ x) : gapRatio x 4 ≤ gapRatio x 5 := by
  refine gapRatio_step_large_single 4 20 (by omega) x (by exact_mod_cast hx) ?_
  rw [sum_Icc_1_4, sum_Icc_1_5]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [show (4 : ℝ) + 1 = 5 by norm_num, show (4 : ℝ) + 2 = 6 by norm_num, Real.log_one, sub_zero]
  have h2 := log_two_bounds; have h3 := log_three_bounds; have h5 := log_five_bounds
  have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hl6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [hl4, hl6]
  have hb1 : Real.log 5 ^ 2 ≤ (32189 / 20000 : ℝ) ^ 2 := by nlinarith
  have hb2 : (Real.log 5 - Real.log 2) ^ 2 ≤ (32189 / 20000 - 34657 / 50000 : ℝ) ^ 2 := by nlinarith
  have hb3 : (Real.log 5 - Real.log 3) ^ 2 ≤ (32189 / 20000 - 5493 / 5000 : ℝ) ^ 2 := by nlinarith
  have hb4 : (Real.log 5 - 2 * Real.log 2) ^ 2 ≤ (32189 / 20000 - 2 * 34657 / 50000 : ℝ) ^ 2 := by nlinarith
  have hbr : (34657 / 50000 + 5493 / 5000 - 32189 / 20000 : ℝ) ^ 2 ≤
      (Real.log 2 + Real.log 3 - Real.log 5) ^ 2 := by nlinarith
  have hnum : (((1 * 6 : ℝ) / 5 ^ 2) ^ 20 * (32189 / 20000 : ℝ) ^ 2 +
      ((2 * 6 : ℝ) / 5 ^ 2) ^ 20 * (32189 / 20000 - 34657 / 50000 : ℝ) ^ 2 +
      ((3 * 6 : ℝ) / 5 ^ 2) ^ 20 * (32189 / 20000 - 5493 / 5000 : ℝ) ^ 2 +
      ((4 * 6 : ℝ) / 5 ^ 2) ^ 20 * (32189 / 20000 - 2 * 34657 / 50000 : ℝ) ^ 2) *
      (((1 : ℝ) / 6) ^ 20 + ((2 : ℝ) / 6) ^ 20 + ((3 : ℝ) / 6) ^ 20 + ((4 : ℝ) / 6) ^ 20 + ((5 : ℝ) / 6) ^ 20 + 1 / 2) ≤
      (1 / 2) * (34657 / 50000 + 5493 / 5000 - 32189 / 20000 : ℝ) ^ 2 := by norm_num
  have hSpos : 0 ≤ ((1 : ℝ) / 6) ^ 20 + ((2 : ℝ) / 6) ^ 20 + ((3 : ℝ) / 6) ^ 20 + ((4 : ℝ) / 6) ^ 20 + ((5 : ℝ) / 6) ^ 20 + 1 / 2 := by positivity
  have hL : (((1 * 6 : ℝ) / 5 ^ 2) ^ 20 * Real.log 5 ^ 2 +
      ((2 * 6 : ℝ) / 5 ^ 2) ^ 20 * (Real.log 5 - Real.log 2) ^ 2 +
      ((3 * 6 : ℝ) / 5 ^ 2) ^ 20 * (Real.log 5 - Real.log 3) ^ 2 +
      ((4 * 6 : ℝ) / 5 ^ 2) ^ 20 * (Real.log 5 - 2 * Real.log 2) ^ 2) ≤
      (((1 * 6 : ℝ) / 5 ^ 2) ^ 20 * (32189 / 20000 : ℝ) ^ 2 +
      ((2 * 6 : ℝ) / 5 ^ 2) ^ 20 * (32189 / 20000 - 34657 / 50000 : ℝ) ^ 2 +
      ((3 * 6 : ℝ) / 5 ^ 2) ^ 20 * (32189 / 20000 - 5493 / 5000 : ℝ) ^ 2 +
      ((4 * 6 : ℝ) / 5 ^ 2) ^ 20 * (32189 / 20000 - 2 * 34657 / 50000 : ℝ) ^ 2) := by gcongr
  nlinarith

lemma gapRatio_step_5_large (x : ℝ) (hx : 24 ≤ x) : gapRatio x 5 ≤ gapRatio x 6 := by
  refine gapRatio_step_large_single 5 24 (by omega) x (by exact_mod_cast hx) ?_
  rw [sum_Icc_1_5, sum_Icc_1_6]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [show (5 : ℝ) + 1 = 6 by norm_num, show (5 : ℝ) + 2 = 7 by norm_num, Real.log_one, sub_zero]
  have h2 := log_two_bounds; have h3 := log_three_bounds; have h5 := log_five_bounds; have h7 := log_seven_bounds
  have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hl6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [hl4, hl6]
  have hb1 : (Real.log 2 + Real.log 3) ^ 2 ≤ (13863 / 20000 + 54931 / 50000 : ℝ) ^ 2 := by nlinarith
  have hb2 : (Real.log 2 + Real.log 3 - Real.log 2) ^ 2 ≤ (54931 / 50000 : ℝ) ^ 2 := by nlinarith
  have hb3 : (Real.log 2 + Real.log 3 - Real.log 3) ^ 2 ≤ (13863 / 20000 : ℝ) ^ 2 := by nlinarith
  have hb4 : (Real.log 2 + Real.log 3 - 2 * Real.log 2) ^ 2 ≤ (54931 / 50000 - 34657 / 50000 : ℝ) ^ 2 := by nlinarith
  have hb5 : (Real.log 2 + Real.log 3 - Real.log 5) ^ 2 ≤ (13863 / 20000 + 54931 / 50000 - 80471 / 50000 : ℝ) ^ 2 := by nlinarith
  have hbr : (194589 / 100000 - (13863 / 20000 + 54931 / 50000) : ℝ) ^ 2 ≤
      (Real.log 7 - (Real.log 2 + Real.log 3)) ^ 2 := by nlinarith
  have hnum : (((1 * 7 : ℝ) / 6 ^ 2) ^ 24 * (13863 / 20000 + 54931 / 50000 : ℝ) ^ 2 +
      ((2 * 7 : ℝ) / 6 ^ 2) ^ 24 * (54931 / 50000 : ℝ) ^ 2 +
      ((3 * 7 : ℝ) / 6 ^ 2) ^ 24 * (13863 / 20000 : ℝ) ^ 2 +
      ((4 * 7 : ℝ) / 6 ^ 2) ^ 24 * (54931 / 50000 - 34657 / 50000 : ℝ) ^ 2 +
      ((5 * 7 : ℝ) / 6 ^ 2) ^ 24 * (13863 / 20000 + 54931 / 50000 - 80471 / 50000 : ℝ) ^ 2) *
      (((1 : ℝ) / 7) ^ 24 + ((2 : ℝ) / 7) ^ 24 + ((3 : ℝ) / 7) ^ 24 + ((4 : ℝ) / 7) ^ 24 +
        ((5 : ℝ) / 7) ^ 24 + ((6 : ℝ) / 7) ^ 24 + 1 / 2) ≤
      (1 / 2) * (194589 / 100000 - (13863 / 20000 + 54931 / 50000) : ℝ) ^ 2 := by norm_num
  have hSpos : 0 ≤ ((1 : ℝ) / 7) ^ 24 + ((2 : ℝ) / 7) ^ 24 + ((3 : ℝ) / 7) ^ 24 + ((4 : ℝ) / 7) ^ 24 +
      ((5 : ℝ) / 7) ^ 24 + ((6 : ℝ) / 7) ^ 24 + 1 / 2 := by positivity
  have hL : (((1 * 7 : ℝ) / 6 ^ 2) ^ 24 * (Real.log 2 + Real.log 3) ^ 2 +
      ((2 * 7 : ℝ) / 6 ^ 2) ^ 24 * (Real.log 2 + Real.log 3 - Real.log 2) ^ 2 +
      ((3 * 7 : ℝ) / 6 ^ 2) ^ 24 * (Real.log 2 + Real.log 3 - Real.log 3) ^ 2 +
      ((4 * 7 : ℝ) / 6 ^ 2) ^ 24 * (Real.log 2 + Real.log 3 - 2 * Real.log 2) ^ 2 +
      ((5 * 7 : ℝ) / 6 ^ 2) ^ 24 * (Real.log 2 + Real.log 3 - Real.log 5) ^ 2) ≤
      (((1 * 7 : ℝ) / 6 ^ 2) ^ 24 * (13863 / 20000 + 54931 / 50000 : ℝ) ^ 2 +
      ((2 * 7 : ℝ) / 6 ^ 2) ^ 24 * (54931 / 50000 : ℝ) ^ 2 +
      ((3 * 7 : ℝ) / 6 ^ 2) ^ 24 * (13863 / 20000 : ℝ) ^ 2 +
      ((4 * 7 : ℝ) / 6 ^ 2) ^ 24 * (54931 / 50000 - 34657 / 50000 : ℝ) ^ 2 +
      ((5 * 7 : ℝ) / 6 ^ 2) ^ 24 * (13863 / 20000 + 54931 / 50000 - 80471 / 50000 : ℝ) ^ 2) := by gcongr
  nlinarith

/-! ### Tightened PowerSumTailFour for `m >= 6`, `4*(m+1) <= x` -/

lemma sq_exp_neg_le_of_four_le (v : ℝ) (hv : 4 ≤ v) :
    v ^ 2 * Real.exp (-v) ≤ 16 * Real.exp (-2) * Real.exp (-v / 2) := by
  let t := v - 4
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have h1 : v ^ 2 ≤ 16 * Real.exp (t / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ t / 2 by positivity) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    have hv_eq : v = 4 + t := by dsimp only [t]; ring
    rw [hv_eq]
    nlinarith
  calc
    v ^ 2 * Real.exp (-v) ≤ 16 * Real.exp (t / 2) * Real.exp (-v) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = 16 * Real.exp (-2) * Real.exp (-v / 2) := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; dsimp only [t]; ring

lemma scaled_gap_ratio_bound_tight (m : ℕ) (x : ℝ) (hx : 4 * ((m : ℝ) + 1) ≤ x) :
    x ^ 2 * gapRatio x m ≤ 7 / 10 := by
  dsimp only [gapRatio]
  have hS : 0 ≤ ∑ k ∈ Icc 1 m, Real.exp (x * (Real.log k - Real.log ((m + 1 : ℕ) : ℝ))) :=
    sum_nonneg fun _ _ => Real.exp_nonneg _
  have hD : 0 < (∑ k ∈ Icc 1 m, Real.exp (x * (Real.log k - Real.log ((m + 1 : ℕ) : ℝ)))) + 1 / 2 := by
    linarith
  rw [← mul_div_assoc, div_le_iff₀ hD]
  have hsum : x ^ 2 * (∑ k ∈ Icc 1 m, Real.exp (x * (Real.log k - Real.log ((m + 1 : ℕ) : ℝ))) *
      (Real.log ((m + 1 : ℕ) : ℝ) - Real.log k) ^ 2) ≤ 7 / 20 := by
    have hterm : x ^ 2 * (∑ k ∈ Icc 1 m, Real.exp (x * (Real.log k - Real.log ((m + 1 : ℕ) : ℝ))) *
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log k) ^ 2) ≤
        16 * Real.exp (-2) * ∑ k ∈ Icc 1 m, (Real.exp (-2)) ^ (m + 1 - k) := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro k hk
      have hk1 : 0 < (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
      have hkm : k ≤ m := (mem_Icc.mp hk).2
      let g := Real.log ((m + 1 : ℕ) : ℝ) - Real.log k
      have hg_lo : ((m : ℝ) + 1 - k) / ((m : ℝ) + 1) ≤ g := by
        simpa [g, Nat.cast_add, Nat.cast_one] using PowerSumTailFour.log_gap_lower m k hk
      have hg0 : 0 ≤ g := by
        have : 0 ≤ ((m : ℝ) + 1 - k) / ((m : ℝ) + 1) := by
          have : (k : ℝ) ≤ m := by exact_mod_cast hkm
          apply div_nonneg <;> linarith
        exact this.trans hg_lo
      have hxg : 4 * ((m : ℝ) + 1 - k) ≤ x * g := by
        have h1 : ((m : ℝ) + 1) * (((m : ℝ) + 1 - k) / ((m : ℝ) + 1)) = (m : ℝ) + 1 - k := by
          field_simp
        have h2 := mul_le_mul_of_nonneg_left hg_lo (show 0 ≤ (m : ℝ) + 1 by positivity)
        have h3 := mul_le_mul_of_nonneg_right hx hg0
        nlinarith
      have hxg4 : 4 ≤ x * g := by
        have : (k : ℝ) ≤ m := by exact_mod_cast hkm
        linarith
      have hpt := sq_exp_neg_le_of_four_le (x * g) hxg4
      have hexp_le : Real.exp (-(x * g) / 2) ≤ (Real.exp (-2)) ^ (m + 1 - k) := by
        have h1 : Real.exp (-(x * g) / 2) ≤ Real.exp (-2 * ((m : ℝ) + 1 - k)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-2 * ((m : ℝ) + 1 - k)) = (Real.exp (-2)) ^ (m + 1 - k) := by
          rw [← Real.exp_nat_mul]
          congr 1
          rw [Nat.cast_sub (by omega : k ≤ m + 1), Nat.cast_add, Nat.cast_one]; ring
        exact h1.trans_eq h2
      have hLHS : x ^ 2 * (Real.exp (x * (Real.log k - Real.log ((m + 1 : ℕ) : ℝ))) * g ^ 2) =
          (x * g) ^ 2 * Real.exp (-(x * g)) := by
        have he : x * (Real.log k - Real.log ((m + 1 : ℕ) : ℝ)) = -(x * g) := by dsimp only [g]; ring
        rw [he]; ring
      rw [hLHS]
      exact hpt.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    have hgeom : ∀ (k0 : ℕ) (r : ℝ), 0 ≤ r → r < 1 → ∑ k ∈ Finset.Icc 1 k0, r ^ (k0 + 1 - k) ≤ r / (1 - r) := by
      intro k0 r hr0 hr1
      induction k0 with
      | zero => simp; positivity
      | succ n ih =>
        rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
        have hshift : (∑ k ∈ Finset.Icc 1 n, r ^ (n + 1 + 1 - k)) = r * ∑ k ∈ Finset.Icc 1 n, r ^ (n + 1 - k) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro k hk
          have hkn : k ≤ n := (mem_Icc.mp hk).2
          rw [show n + 1 + 1 - k = (n + 1 - k) + 1 by omega, pow_succ]; ring
        rw [hshift, show n + 1 + 1 - (n + 1) = 1 by omega, pow_one]
        have h1 : r * (r / (1 - r)) + r = r / (1 - r) := by field_simp [(show 1 - r ≠ 0 by linarith)]; ring
        nlinarith [mul_le_mul_of_nonneg_left ih hr0]
    have he2_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hge := hgeom m (Real.exp (-2)) (Real.exp_nonneg _) he2_lt
    have hcomb := hterm.trans (mul_le_mul_of_nonneg_left hge (by positivity))
    have hnum : 16 * Real.exp (-2) * (Real.exp (-2) / (1 - Real.exp (-2))) ≤ 7 / 20 := by
      have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have he2_lo : (7.389 : ℝ) ≤ Real.exp 2 := by rw [he2]; nlinarith
      have hrew : 16 * Real.exp (-2) * (Real.exp (-2) / (1 - Real.exp (-2))) =
          16 / (Real.exp 2 * (Real.exp 2 - 1)) := by
        rw [Real.exp_neg]
        have hp : 0 < Real.exp 2 := Real.exp_pos 2
        have hne : Real.exp 2 - 1 ≠ 0 := by linarith
        field_simp [hp.ne', hne]
      rw [hrew, div_le_iff₀ (by nlinarith)]
      nlinarith
    exact hcomb.trans hnum
  nlinarith

lemma gapRatio_step_tight (m : ℕ) (hm : 6 ≤ m) (x : ℝ) (hx : 4 * ((m : ℝ) + 1) ≤ x) :
    gapRatio x m ≤ gapRatio x (m + 1) := by
  let U := fun j : ℕ => ∑ k ∈ Icc 1 j,
    Real.exp (x * (Real.log k - Real.log ((j : ℝ) + 1))) *
      (Real.log ((j : ℝ) + 1) - Real.log k) ^ 2
  let S := fun j : ℕ => ∑ k ∈ Icc 1 j,
    Real.exp (x * (Real.log k - Real.log ((j : ℝ) + 1)))
  let E := gapRatio x m
  have hS : ∀ j, 0 ≤ S j := fun j => sum_nonneg fun _ _ => Real.exp_nonneg _
  have hU : ∀ j, 0 ≤ U j := fun j => sum_nonneg fun _ _ => by positivity
  have hD : 0 < S m + 1 / 2 := by linarith [hS m]
  have hE0 : 0 ≤ E := div_nonneg (by simpa [U, Nat.cast_add, Nat.cast_one] using hU m)
    (by simpa [S, Nat.cast_add, Nat.cast_one] using hD.le)
  have hE : x ^ 2 * E ≤ 7 / 10 := scaled_gap_ratio_bound_tight m x hx
  have hrel : U m = E * (S m + 1 / 2) := by
    have hEm : E = U m / (S m + 1 / 2) := by dsimp only [E, gapRatio, U, S]; simp
    rw [hEm]; exact (div_mul_cancel₀ (U m) hD.ne').symm
  have hx28 : 28 ≤ x := by
    have hm6 : (6 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hconv : ConvexOn ℝ (Set.Ioc 0 (((m : ℝ) + 1) / ((m : ℝ) + 2)))
      (fun t : ℝ => Real.exp (x * Real.log t) * ((Real.log t) ^ 2 - E)) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioc 0 (((m : ℝ) + 1) / ((m : ℝ) + 2)))
      (f' := fun t : ℝ => Real.exp ((x - 1) * Real.log t) * (x * ((Real.log t) ^ 2 - E) + 2 * Real.log t))
      (f'' := fun t : ℝ => Real.exp ((x - 2) * Real.log t) *
        (x * (x - 1) * ((Real.log t) ^ 2 - E) + (4 * x - 2) * Real.log t + 2))
    · intro t ht; exact (PowerSumTailFour.hasDerivAt_moment_difference x E t ht.1).continuousAt.continuousWithinAt
    · intro t ht; exact (PowerSumTailFour.hasDerivAt_moment_difference x E t (interior_subset ht).1).hasDerivWithinAt
    · intro t ht; exact (PowerSumTailFour.hasDerivAt_moment_difference_first x E t (interior_subset ht).1).hasDerivWithinAt
    · intro t ht
      have ht0 : 0 < t := (interior_subset ht).1
      have htr : t ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2) := (interior_subset ht).2
      have hm2 : 0 < (m : ℝ) + 2 := by positivity
      let u := -Real.log t
      have hulow : 1 / ((m : ℝ) + 3 / 2) ≤ u := by
        have h1 : Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1)) ≤ u := by
          dsimp only [u]
          have hinv : ((m : ℝ) + 2) / ((m : ℝ) + 1) ≤ t⁻¹ := by
            rw [le_inv_comm₀ (by positivity) ht0]
            simpa [inv_div] using htr
          have hlog := Real.log_le_log (by positivity) hinv
          rw [Real.log_inv] at hlog; exact hlog
        let q : ℝ := 1 / (2 * (m : ℝ) + 3)
        have hq0 : 0 ≤ q := by dsimp only [q]; positivity
        have hq1 : q < 1 := by dsimp only [q]; rw [div_lt_one (by positivity)]; linarith
        have h2 := two_mul_le_log_one_add_div_one_sub q hq0 hq1
        have hqeq : (1 + q) / (1 - q) = ((m : ℝ) + 2) / ((m : ℝ) + 1) := by
          dsimp only [q]
          have h1 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
          have h2' : ((m : ℝ) + 1) ≠ 0 := by positivity
          have h3 : (1 : ℝ) - 1 / (2 * (m : ℝ) + 3) ≠ 0 := by
            have : (1 : ℝ) / (2 * (m : ℝ) + 3) < 1 := by rw [div_lt_one (by positivity)]; linarith
            linarith
          rw [div_eq_div_iff h3 h2']
          field_simp [h1]
          ring
        rw [hqeq] at h2
        have hq2 : 2 * q = 1 / ((m : ℝ) + 3 / 2) := by
          dsimp only [q]; field_simp [(show 2 * (m : ℝ) + 3 ≠ 0 by positivity), (show (m : ℝ) + 3 / 2 ≠ 0 by positivity)]
        linarith
      let y := x * u
      have hy : 56 / 15 ≤ y := by
        have hm6 : (6 : ℝ) ≤ m := by exact_mod_cast hm
        have h1 : 4 * ((m : ℝ) + 1) / ((m : ℝ) + 3 / 2) ≤ y := by
          dsimp only [y]
          have hmul := mul_le_mul hx hulow (by positivity) (by linarith)
          simpa [div_eq_mul_inv] using hmul
        have h2 : (56 / 15 : ℝ) ≤ 4 * ((m : ℝ) + 1) / ((m : ℝ) + 3 / 2) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        exact h2.trans h1
      have hpoly : 0 ≤ x * (x - 1) * (u ^ 2 - E) - (4 * x - 2) * u + 2 := by
        have hxE : x * (x - 1) * E ≤ 7 / 10 := by
          have : x * (x - 1) * E ≤ x ^ 2 * E := by nlinarith [hE0]
          linarith
        have hmain : (58 / 75 : ℝ) ≤ (1 - 1 / x) * y ^ 2 - (4 - 2 / x) * y + 2 := by
          have hy2 : 0 ≤ y * (y - 2) := by nlinarith
          have hxinv : 1 / x ≤ 1 / 28 := one_div_le_one_div_of_le (by norm_num) hx28
          have h1 : (27 / 28 : ℝ) * y ^ 2 - (55 / 14 : ℝ) * y + 2 ≤ (1 - 1 / x) * y ^ 2 - (4 - 2 / x) * y + 2 := by
            have he : ((1 - 1 / x) * y ^ 2 - (4 - 2 / x) * y + 2) - ((27 / 28 : ℝ) * y ^ 2 - (55 / 14 : ℝ) * y + 2) =
                (1 / 28 - 1 / x) * (y * (y - 2)) := by ring
            have : 0 ≤ (1 / 28 - 1 / x) * (y * (y - 2)) := mul_nonneg (by linarith) hy2
            linarith
          have h2 : (58 / 75 : ℝ) ≤ (27 / 28 : ℝ) * y ^ 2 - (55 / 14 : ℝ) * y + 2 := by
            have hsq : 0 ≤ (y - 56 / 15) ^ 2 := sq_nonneg _
            nlinarith
          exact h2.trans h1
        have heq : x * (x - 1) * u ^ 2 - (4 * x - 2) * u + 2 = (1 - 1 / x) * y ^ 2 - (4 - 2 / x) * y + 2 := by
          dsimp only [y]; field_simp [(show x ≠ 0 by linarith)]
        linarith
      apply mul_nonneg (Real.exp_nonneg _)
      have heq2 : x * (x - 1) * ((Real.log t) ^ 2 - E) + (4 * x - 2) * Real.log t + 2 =
          x * (x - 1) * (u ^ 2 - E) - (4 * x - 2) * u + 2 := by dsimp only [u]; ring
      rw [heq2]; exact hpoly
  have ht := PowerSumTailFour.convex_sum_step_on m _ hconv
  rw [PowerSumTailFour.difference_sum] at ht
  have he := PowerSumTailFour.difference_sum (m + 1) x E
  norm_num only [Nat.cast_add, Nat.cast_one, add_assoc] at he
  rw [he] at ht
  have ht' : ((m : ℝ) + 1) * (U m - E * S m) ≤ m * (U (m + 1) - E * S (m + 1)) := by
    simpa only [U, S, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using ht
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hnew : E * (S (m + 1) + 1 / 2) ≤ U (m + 1) := by
    by_contra! hbad
    have hh := mul_lt_mul_of_pos_left hbad hm0
    nlinarith only [ht', hrel, hE0, hh]
  have hDn : 0 < S (m + 1) + 1 / 2 := by linarith [hS (m + 1)]
  have hr := (le_div_iff₀ hDn).mpr hnew
  simpa only [gapRatio, E, U, S, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two] using hr


/-! ## Section 7: Abel-Plana bounds for `T_0` and `T_2` (`M >= 4`, `9/2 <= x <= 4*M`) -/

lemma integral_add3_fun {f1 f2 f3 : ℝ → ℝ} {s : Set ℝ}
    (h1 : IntegrableOn f1 s volume) (h2 : IntegrableOn f2 s volume) (h3 : IntegrableOn f3 s volume) :
    (∫ x in s, (f1 x + f2 x + f3 x)) = (∫ x in s, f1 x) + (∫ x in s, f2 x) + (∫ x in s, f3 x) := by
  have h12 : IntegrableOn (fun x => f1 x + f2 x) s volume := h1.add h2
  rw [MeasureTheory.integral_add h12 h3, MeasureTheory.integral_add h1 h2]

lemma integral_add4_fun {f1 f2 f3 f4 : ℝ → ℝ} {s : Set ℝ}
    (h1 : IntegrableOn f1 s volume) (h2 : IntegrableOn f2 s volume)
    (h3 : IntegrableOn f3 s volume) (h4 : IntegrableOn f4 s volume) :
    (∫ x in s, (f1 x + f2 x + f3 x + f4 x)) =
      (∫ x in s, f1 x) + (∫ x in s, f2 x) + (∫ x in s, f3 x) + (∫ x in s, f4 x) := by
  have h12 : IntegrableOn (fun x => f1 x + f2 x) s volume := h1.add h2
  have h123 : IntegrableOn (fun x => f1 x + f2 x + f3 x) s volume := h12.add h3
  rw [MeasureTheory.integral_add h123 h4, MeasureTheory.integral_add h12 h3, MeasureTheory.integral_add h1 h2]

noncomputable def W_ap (M : ℕ) (v : ℝ) : ℝ :=
  1 / (Real.exp (2 * π * (M : ℝ) * v) - 1) -
  1 / (Real.exp (2 * π * ((M + 1 : ℕ) : ℝ) * v) - 1)

lemma W_ap_nonneg (M : ℕ) (hM : 0 < M) (v : ℝ) (hv : 0 < v) : 0 ≤ W_ap M v := by
  dsimp only [W_ap]
  have h1 : 0 < Real.exp (2 * π * (M : ℝ) * v) - 1 := by
    have : 1 < Real.exp (2 * π * (M : ℝ) * v) := Real.one_lt_exp_iff.mpr (by positivity)
    linarith
  have h2 : Real.exp (2 * π * (M : ℝ) * v) - 1 ≤ Real.exp (2 * π * ((M + 1 : ℕ) : ℝ) * v) - 1 := by
    have : 2 * π * (M : ℝ) * v ≤ 2 * π * ((M + 1 : ℕ) : ℝ) * v := by
      have : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ M
      have h2pv : 0 < 2 * π * v := by positivity
      nlinarith
    linarith [Real.exp_le_exp.mpr this]
  linarith [one_div_le_one_div_of_le h1 h2]

lemma arg_one_add_mul_I (v : ℝ) : Complex.arg (1 + (v : ℂ) * Complex.I) = Real.arctan v := by
  have hr : 0 < Real.sqrt (1 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hθ : Real.arctan v ∈ Set.Ioc (-π) π := by
    have hm := Real.arctan_mem_Ioo v
    exact ⟨by linarith [hm.1, Real.pi_pos], by linarith [hm.2, Real.pi_pos]⟩
  have heq : 1 + (v : ℂ) * Complex.I =
      (Real.sqrt (1 + v ^ 2) : ℂ) * (Complex.cos (Real.arctan v) + Complex.sin (Real.arctan v) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan, Real.sin_arctan]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      field_simp [hr.ne']
    · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one,
        Complex.add_re, Complex.mul_re, sub_zero]
      field_simp [hr.ne']
  rw [heq]
  exact Complex.arg_mul_cos_add_sin_mul_I hr hθ

lemma norm_one_add_mul_I (v : ℝ) : ‖1 + (v : ℂ) * Complex.I‖ = Real.sqrt (1 + v ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp

lemma clog_one_add_mul_I (v : ℝ) :
    Complex.log (1 + (v : ℂ) * Complex.I) =
      ((1 / 2 * Real.log (1 + v ^ 2) : ℝ) : ℂ) + (Real.arctan v : ℂ) * Complex.I := by
  apply Complex.ext
  · rw [Complex.log_re, norm_one_add_mul_I, Real.log_sqrt (by positivity)]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]
    ring
  · rw [Complex.log_im, arg_one_add_mul_I]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]

lemma cpow_one_add_mul_I (x v : ℝ) :
    (1 + (v : ℂ) * Complex.I) ^ (x : ℂ) =
      (((1 + v ^ 2) ^ (x / 2) : ℝ) : ℂ) *
        ((Real.cos (x * Real.arctan v) : ℂ) + (Real.sin (x * Real.arctan v) : ℂ) * Complex.I) := by
  have hne : (1 : ℂ) + (v : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this
  rw [Complex.cpow_def_of_ne_zero hne, clog_one_add_mul_I]
  have hmul : (((1 / 2 * Real.log (1 + v ^ 2) : ℝ) : ℂ) + (Real.arctan v : ℂ) * Complex.I) * (x : ℂ) =
      (((x / 2 * Real.log (1 + v ^ 2) : ℝ) : ℂ)) + ((x * Real.arctan v : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hmul, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  congr 2
  rw [Real.rpow_def_of_pos (by positivity : 0 < 1 + v ^ 2), mul_comm]

lemma im_fc0_one_add_mul_I (x v : ℝ) :
    ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ)).im =
      (1 + v ^ 2) ^ (x / 2) * Real.sin (x * Real.arctan v) := by
  rw [cpow_one_add_mul_I]
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one, Complex.mul_re, sub_zero]

lemma im_fc2_one_add_mul_I (x v : ℝ) :
    ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2).im =
      (1 + v ^ 2) ^ (x / 2) *
        (((1 / 2 * Real.log (1 + v ^ 2)) ^ 2 - Real.arctan v ^ 2) * Real.sin (x * Real.arctan v) +
          2 * (1 / 2 * Real.log (1 + v ^ 2)) * Real.arctan v * Real.cos (x * Real.arctan v)) := by
  rw [cpow_one_add_mul_I, clog_one_add_mul_I]
  simp only [sq, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma norm_fc0_mul_I (x v : ℝ) (hv : 0 < v) :
    ‖((v : ℂ) * Complex.I) ^ (x : ℂ)‖ = v ^ x := by
  rw [Complex.norm_cpow_real]
  simp [abs_of_pos hv]

lemma norm_fc2_mul_I (x v : ℝ) (hv : 0 < v) :
    ‖((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2‖ =
      v ^ x * (Real.log v ^ 2 + (π / 2) ^ 2) := by
  rw [norm_mul, norm_pow, norm_fc0_mul_I x v hv]
  congr 1
  have hlog : Complex.log ((v : ℂ) * Complex.I) = (Real.log v : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.log_re]; simp [abs_of_pos hv]
    · rw [Complex.log_im, Complex.arg_real_mul Complex.I hv, Complex.arg_I]; simp
  rw [hlog, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

lemma rpow_le_one_add_pow_ceil (t x : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    t ^ x ≤ 1 + t ^ Nat.ceil x := by
  by_cases ht1 : t ≤ 1
  · have h1 : t ^ x ≤ 1 := Real.rpow_le_one ht ht1 hx
    linarith [pow_nonneg ht (Nat.ceil x)]
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    have hle : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    have h1 : t ^ x ≤ t ^ (Nat.ceil x : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1' hle
    rw [Real.rpow_natCast] at h1
    linarith

lemma inv_exp_sub_one_le (a : ℝ) (ha : 0 < a) :
    1 / (Real.exp a - 1) ≤ (1 + 1 / a) * Real.exp (-a) := by
  have he1 : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
  have he_ge : a ≤ Real.exp a - 1 := by linarith [Real.add_one_le_exp a]
  have h1 : 1 / (Real.exp a - 1) = Real.exp (-a) * (1 + 1 / (Real.exp a - 1)) := by
    rw [Real.exp_neg]
    have hp : 0 < Real.exp a := Real.exp_pos a
    field_simp [hp.ne', (show Real.exp a - 1 ≠ 0 by linarith)]
    ring
  rw [h1, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  have h2 : 1 / (Real.exp a - 1) ≤ 1 / a := one_div_le_one_div_of_le ha he_ge
  linarith

lemma abel_plana_integrable_term (M : ℕ) (hM : 0 < M) (g : ℝ → ℝ)
    (hg_cont : ContinuousOn g (Ioi 0))
    (hdb : ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, 1 ≤ K ∧ ∀ v : ℝ, 0 < v → |g v| ≤ C * (v + v ^ K)) :
    IntegrableOn (fun v : ℝ => g v * (1 / (Real.exp (2 * π * (M : ℝ) * v) - 1))) (Ioi 0) volume := by
  obtain ⟨C, hC0, K, hK1, hg⟩ := hdb
  let B : ℝ := 2 * π * (M : ℝ)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hmaj : IntegrableOn (fun v : ℝ =>
      (C * (v ^ 1 + v ^ K) + (C / B) * (v ^ 0 + v ^ (K - 1))) * Real.exp (-B * v)) (Ioi 0) volume := by
    have i0 := (integrableOn_pow_mul_exp_neg_Ioi 0 B hB).const_mul (C / B)
    have i1 := (integrableOn_pow_mul_exp_neg_Ioi 1 B hB).const_mul C
    have iK := (integrableOn_pow_mul_exp_neg_Ioi K B hB).const_mul C
    have iKm := (integrableOn_pow_mul_exp_neg_Ioi (K - 1) B hB).const_mul (C / B)
    exact IntegrableOn.congr_fun (Integrable.add (Integrable.add i1 iK) (Integrable.add i0 iKm))
      (fun v _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (fun v : ℝ => g v * (1 / (Real.exp (B * v) - 1)))
      (volume.restrict (Ioi 0)) := by
    have h1 : ContinuousOn (fun v : ℝ => 1 / (Real.exp (B * v) - 1)) (Ioi 0) := by
      apply ContinuousOn.div continuousOn_const
      · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const).continuousOn
      · intro v hv
        have : 1 < Real.exp (B * v) := Real.one_lt_exp_iff.mpr (mul_pos hB hv)
        linarith
    exact (hg_cont.mul h1).aestronglyMeasurable measurableSet_Ioi
  refine hmaj.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv0 : 0 < v := hv
  have hBv : 0 < B * v := mul_pos hB hv0
  have hpos : 0 < Real.exp (B * v) - 1 := by linarith [Real.one_lt_exp_iff.mpr hBv]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hpos)]
  calc
    |g v| * (1 / (Real.exp (B * v) - 1))
      ≤ (C * (v + v ^ K)) * ((1 + 1 / (B * v)) * Real.exp (-(B * v))) :=
        mul_le_mul (hg v hv0) (inv_exp_sub_one_le (B * v) hBv) (by positivity) (by positivity)
    _ = (C * (v ^ 1 + v ^ K) + (C / B) * (v ^ 0 + v ^ (K - 1))) * Real.exp (-B * v) := by
        rw [show -(B * v) = -B * v by ring, ← mul_assoc]
        congr 1
        have hKeq : v ^ K = v * v ^ (K - 1) := by
          conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
          ring
        rw [pow_one, pow_zero]
        conv_lhs => rw [hKeq]
        conv_rhs => rw [hKeq]
        field_simp [hB.ne', hv0.ne']

lemma arctan_bounds (v : ℝ) (hv : 0 ≤ v) :
    v - v ^ 3 / 3 ≤ Real.arctan v ∧ Real.arctan v ≤ v := by
  have hc_atan : Continuous (fun t : ℝ => 1 / (1 + t ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)
  have hint : (∫ t in (0 : ℝ)..v, 1 / (1 + t ^ 2)) = Real.arctan v := by
    have h := integral_eq_sub_of_hasDerivAt
      (f := Real.arctan) (f' := fun t => 1 / (1 + t ^ 2))
      (fun t _ => Real.hasDerivAt_arctan t)
      (hc_atan.intervalIntegrable 0 v)
    simpa only [Real.arctan_zero, sub_zero] using h
  have hlo : (∫ t in (0 : ℝ)..v, (1 - t ^ 2)) = v - v ^ 3 / 3 := by
    have h := integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => t - t ^ 3 / 3) (f' := fun t : ℝ => 1 - t ^ 2)
      (fun t _ => ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv (by ring))
      ((by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2).intervalIntegrable 0 v)
    simpa using h
  have hhi : (∫ _t in (0 : ℝ)..v, (1 : ℝ)) = v := by simp
  constructor
  · rw [← hint, ← hlo]
    refine intervalIntegral.integral_mono_on hv
      ((by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2).intervalIntegrable 0 v)
      (hc_atan.intervalIntegrable 0 v) ?_
    intro t _
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)]
    nlinarith [sq_nonneg (t ^ 2)]
  · rw [← hint]
    refine (intervalIntegral.integral_mono_on hv
      (hc_atan.intervalIntegrable 0 v)
      (intervalIntegrable_const (μ := volume)) ?_).trans_eq hhi
    intro t _
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)]
    nlinarith [sq_nonneg t]

lemma log_one_add_bounds (y : ℝ) (hy : 0 ≤ y) :
    y - y ^ 2 / 2 ≤ Real.log (1 + y) ∧ Real.log (1 + y) ≤ y := by
  constructor
  · have hc : ContinuousOn (fun t : ℝ => (1 + t)⁻¹) (Icc 0 y) :=
      ContinuousOn.inv₀ (continuous_const.add continuous_id).continuousOn (fun t ht => by linarith [ht.1])
    have hint : (∫ t in (0 : ℝ)..y, (1 + t)⁻¹) = Real.log (1 + y) := by
      have h := integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => Real.log (1 + t)) (f' := fun t : ℝ => (1 + t)⁻¹)
        (fun t ht => by
          have ht0 : 0 ≤ t := (Set.uIcc_of_le hy ▸ ht).1
          exact (((hasDerivAt_id t).const_add 1).log (by simp; linarith)).congr_deriv (by simp [one_div]))
        (hc.intervalIntegrable_of_Icc hy)
      simpa using h
    have hlo : (∫ t in (0 : ℝ)..y, (1 - t)) = y - y ^ 2 / 2 := by
      have h := integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => t - t ^ 2 / 2) (f' := fun t : ℝ => 1 - t)
        (fun t _ => ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring))
        ((by fun_prop : Continuous fun t : ℝ => 1 - t).intervalIntegrable 0 y)
      simpa using h
    rw [← hint, ← hlo]
    refine intervalIntegral.integral_mono_on hy
      ((by fun_prop : Continuous fun t : ℝ => 1 - t).intervalIntegrable 0 y)
      (hc.intervalIntegrable_of_Icc hy) ?_
    intro t ht
    rw [← one_div, le_div_iff₀ (by linarith [ht.1] : 0 < 1 + t)]
    nlinarith [sq_nonneg t]
  · linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + y)]

lemma half_log_one_add_sq_tangent (v v0 : ℝ) (_hv0 : 0 ≤ v0) (hv : v0 ≤ v) :
    (1 / 2) * Real.log (1 + v ^ 2) ≤ (1 / 2) * Real.log (1 + v0 ^ 2) + (1 / 2) * (v - v0) := by
  have hct : Continuous (fun t : ℝ => t / (1 + t ^ 2)) :=
    continuous_id.div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (1 / 2) * Real.log (1 + s ^ 2)) (t / (1 + t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t :=
      ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by ring)
    exact ((h1.log (by positivity)).const_mul (1 / 2)).congr_deriv (by field_simp)
  have hint : (∫ t in v0..v, t / (1 + t ^ 2)) =
      (1 / 2) * Real.log (1 + v ^ 2) - (1 / 2) * Real.log (1 + v0 ^ 2) :=
    integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hct.intervalIntegrable v0 v)
  have hle : (∫ t in v0..v, t / (1 + t ^ 2)) ≤ ∫ _t in v0..v, (1 / 2 : ℝ) := by
    refine intervalIntegral.integral_mono_on hv (hct.intervalIntegrable v0 v) intervalIntegrable_const ?_
    intro t _
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)]
    nlinarith [sq_nonneg (t - 1)]
  rw [hint, intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

lemma log_sq_le_inv_add (v : ℝ) (hv : 0 < v) :
    Real.log v ^ 2 ≤ (11 / 20 : ℝ) * (v⁻¹ + v) := by
  have haux : ∀ y : ℝ, 1 ≤ y → Real.log y ^ 2 ≤ (11 / 20 : ℝ) * y := by
    intro y hy1
    have hy0 : 0 < y := by linarith
    have hs0 : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    have hlog_le : Real.log (Real.sqrt y / Real.exp 1) ≤ Real.sqrt y / Real.exp 1 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hs0 he0)
    rw [Real.log_div hs0.ne' he0.ne', Real.log_exp, Real.log_sqrt hy0.le] at hlog_le
    have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
    have h1 : Real.log y ≤ 2 * (Real.sqrt y / Real.exp 1) := by linarith
    have hsq : Real.log y ^ 2 ≤ (2 * (Real.sqrt y / Real.exp 1)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn h1 2
    have hsq_eq : (2 * (Real.sqrt y / Real.exp 1)) ^ 2 = (4 / Real.exp 1 ^ 2) * y := by
      rw [mul_pow, div_pow, Real.sq_sqrt hy0.le]; ring
    rw [hsq_eq] at hsq
    have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hc : 4 / Real.exp 1 ^ 2 ≤ 11 / 20 := by
      rw [div_le_iff₀ (sq_pos_of_pos he0)]; nlinarith
    exact hsq.trans (mul_le_mul_of_nonneg_right hc hy0.le)
  by_cases hv1 : 1 ≤ v
  · have h := haux v hv1
    have : 0 ≤ v⁻¹ := inv_nonneg.mpr hv.le
    nlinarith
  · have hv1' : 1 ≤ v⁻¹ := (one_le_inv₀ hv).mpr (le_of_not_ge hv1)
    have h := haux v⁻¹ hv1'
    rw [Real.log_inv, neg_sq] at h
    nlinarith

lemma norm_clog_one_add_mul_I_sq_le (v : ℝ) (hv : 0 ≤ v) :
    (1 / 2 * Real.log (1 + v ^ 2)) ^ 2 + Real.arctan v ^ 2 ≤ v ^ 2 := by
  let g : ℝ → ℝ := fun t => t ^ 2 - (1 / 2 * Real.log (1 + t ^ 2)) ^ 2 - Real.arctan t ^ 2
  have hgd : ∀ t : ℝ, HasDerivAt g
      ((2 / (1 + t ^ 2)) * (t * (1 + t ^ 2) - (t / 2) * Real.log (1 + t ^ 2) - Real.arctan t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hlog : HasDerivAt (fun s : ℝ => 1 / 2 * Real.log (1 + s ^ 2)) (t / (1 + t ^ 2)) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t :=
        ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by ring)
      exact ((ha.log (by positivity)).const_mul (1 / 2)).congr_deriv (by field_simp)
    have h2 : HasDerivAt (fun s : ℝ => (1 / 2 * Real.log (1 + s ^ 2)) ^ 2)
        (2 * (1 / 2 * Real.log (1 + t ^ 2)) * (t / (1 + t ^ 2))) t :=
      (hlog.pow 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s : ℝ => Real.arctan s ^ 2) (2 * Real.arctan t * (1 / (1 + t ^ 2))) t :=
      ((Real.hasDerivAt_arctan t).pow 2).congr_deriv (by ring)
    exact ((h1.sub h2).sub h3).congr_deriv (by field_simp [(show 1 + t ^ 2 ≠ 0 by positivity)])
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hgd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hgd t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := (interior_subset ht : t ∈ Set.Ici 0)
      rw [(hgd t).deriv]
      apply mul_nonneg (by positivity)
      have hlog := (log_one_add_bounds (t ^ 2) (sq_nonneg t)).2
      have hatan := (arctan_bounds t ht0).2
      have hmul : (t / 2) * Real.log (1 + t ^ 2) ≤ (t / 2) * t ^ 2 :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have h3 : 0 ≤ t ^ 3 / 2 := by positivity
      nlinarith
  have hle := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hv) hv
  dsimp only [g] at hle
  simp at hle
  linarith

lemma continuousOn_W_ap (M : ℕ) (hM : 0 < M) : ContinuousOn (W_ap M) (Ioi 0) := by
  unfold W_ap
  have hc_inv : ∀ N : ℕ, 0 < N → ContinuousOn (fun v : ℝ => 1 / (Real.exp (2 * π * (N : ℝ) * v) - 1)) (Ioi 0) := by
    intro N hN
    apply ContinuousOn.div continuousOn_const
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const).continuousOn
    · intro v hv
      have hv0 : 0 < v := hv
      linarith [Real.one_lt_exp_iff.mpr (show 0 < 2 * π * (N : ℝ) * v by positivity)]
  exact (hc_inv M hM).sub (hc_inv (M + 1) (by omega))

lemma continuous_im_fc0_one_add_mul_I (x : ℝ) (hx : 0 ≤ x) :
    Continuous (fun v : ℝ => ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ)).im) := by
  have heq : (fun v : ℝ => ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ)).im) =
      fun v => (1 + v ^ 2) ^ (x / 2) * Real.sin (x * Real.arctan v) := by
    funext v; exact im_fc0_one_add_mul_I x v
  rw [heq]
  have h1 : Continuous (fun v : ℝ => (1 + v ^ 2) ^ (x / 2)) :=
    (Real.continuous_rpow_const (by linarith)).comp (continuous_const.add (continuous_pow 2))
  have h2 : Continuous (fun v : ℝ => Real.sin (x * Real.arctan v)) :=
    Real.continuous_sin.comp (continuous_const.mul Real.continuous_arctan)
  exact h1.mul h2

lemma continuous_im_fc2_one_add_mul_I (x : ℝ) (hx : 0 ≤ x) :
    Continuous (fun v : ℝ => ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2).im) := by
  have heq : (fun v : ℝ => ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2).im) =
      fun v => (1 + v ^ 2) ^ (x / 2) *
        (((1 / 2 * Real.log (1 + v ^ 2)) ^ 2 - Real.arctan v ^ 2) * Real.sin (x * Real.arctan v) +
          2 * (1 / 2 * Real.log (1 + v ^ 2)) * Real.arctan v * Real.cos (x * Real.arctan v)) := by
    funext v; exact im_fc2_one_add_mul_I x v
  rw [heq]
  have h1 : Continuous (fun v : ℝ => (1 + v ^ 2) ^ (x / 2)) :=
    (Real.continuous_rpow_const (by linarith)).comp (continuous_const.add (continuous_pow 2))
  have hlog : Continuous (fun v : ℝ => Real.log (1 + v ^ 2)) :=
    Real.continuousOn_log.comp_continuous (continuous_const.add (continuous_pow 2)) (fun v => (by positivity : (1 + v ^ 2 : ℝ) ≠ 0))
  have hL : Continuous (fun v : ℝ => 1 / 2 * Real.log (1 + v ^ 2)) := continuous_const.mul hlog
  have hat : Continuous Real.arctan := Real.continuous_arctan
  have hsin : Continuous (fun v : ℝ => Real.sin (x * Real.arctan v)) :=
    Real.continuous_sin.comp (continuous_const.mul hat)
  have hcos : Continuous (fun v : ℝ => Real.cos (x * Real.arctan v)) :=
    Real.continuous_cos.comp (continuous_const.mul hat)
  exact h1.mul ((((hL.pow 2).sub (hat.pow 2)).mul hsin).add (((continuous_const.mul hL).mul hat).mul hcos))

lemma continuousOn_im_fc0_mul_I (x : ℝ) :
    ContinuousOn (fun v : ℝ => (((v : ℂ) * Complex.I) ^ (x : ℂ)).im) (Ioi 0) := by
  intro v hv
  have hv0 : 0 < v := hv
  have hslit : (v : ℂ) * Complex.I ∈ Complex.slitPlane :=
    mem_slitPlane_of_nonneg_of_ne_zero (by simp) (by simp [hv0.ne'])
  have hmap : ContinuousAt (fun t : ℝ => (t : ℂ) * Complex.I) v :=
    (Complex.continuous_ofReal.mul continuous_const).continuousAt
  have hc : ContinuousAt (fun z : ℂ => (z ^ (x : ℂ)).im) ((v : ℂ) * Complex.I) :=
    Complex.continuous_im.continuousAt.comp (differentiableAt_cpow_const_slitPlane hslit (x : ℂ)).continuousAt
  exact (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) * Complex.I) hc hmap).continuousWithinAt

lemma continuousOn_im_fc2_mul_I (x : ℝ) :
    ContinuousOn (fun v : ℝ => (((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im) (Ioi 0) := by
  intro v hv
  have hv0 : 0 < v := hv
  have hslit : (v : ℂ) * Complex.I ∈ Complex.slitPlane :=
    mem_slitPlane_of_nonneg_of_ne_zero (by simp) (by simp [hv0.ne'])
  have hmap : ContinuousAt (fun t : ℝ => (t : ℂ) * Complex.I) v :=
    (Complex.continuous_ofReal.mul continuous_const).continuousAt
  have hc1 : ContinuousAt (fun z : ℂ => z ^ (x : ℂ)) ((v : ℂ) * Complex.I) :=
    (differentiableAt_cpow_const_slitPlane hslit (x : ℂ)).continuousAt
  have hc2 : ContinuousAt (fun z : ℂ => (Complex.log z) ^ 2) ((v : ℂ) * Complex.I) :=
    (Complex.hasDerivAt_log hslit).continuousAt.pow 2
  have hc : ContinuousAt (fun z : ℂ => (z ^ (x : ℂ) * (Complex.log z) ^ 2).im) ((v : ℂ) * Complex.I) :=
    Complex.continuous_im.continuousAt.comp (hc1.mul hc2)
  exact (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) * Complex.I) hc hmap).continuousWithinAt

lemma abel_plana_diff_f0 (M : ℕ) (hM : 0 < M) (x : ℝ) (hx : 4 ≤ x) :
    trapezoidal_integral (fun t : ℝ => t ^ x) M 0 1 -
      trapezoidal_integral (fun t : ℝ => t ^ x) (M + 1) 0 1 =
    2 * ∫ v in Ioi (0 : ℝ),
      ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) - ((v : ℂ) * Complex.I) ^ (x : ℂ)).im * W_ap M v := by
  have htrap : trapezoidal_integral (fun t : ℝ => t ^ x) M 0 1 -
      trapezoidal_integral (fun t : ℝ => t ^ x) (M + 1) 0 1 =
      trapezoidal_error (fun t : ℝ => t ^ x) M 0 1 -
      trapezoidal_error (fun t : ℝ => t ^ x) (M + 1) 0 1 := by
    dsimp only [trapezoidal_error]; ring
  rw [htrap]
  let Fc : ℂ → ℂ := fun z => z ^ (x : ℂ)
  let f0 : ℝ → ℝ := fun t => t ^ x
  let f1 : ℝ → ℝ := fun t => x * t ^ (x - 1)
  let f2 : ℝ → ℝ := fun t => x * (x - 1) * t ^ (x - 2)
  have hc0 : ContinuousOn f0 (Icc 0 1) := (Real.continuous_rpow_const (by linarith)).continuousOn
  have hc1 : ContinuousOn f1 (Icc 0 1) := (continuous_const.mul (Real.continuous_rpow_const (by linarith))).continuousOn
  have hd01 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f0 (f1 t) t := fun t ht =>
    (Real.hasDerivAt_rpow_const (p := x) (Or.inl ht.1.ne'))
  have hd12 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f1 (f2 t) t := fun t ht =>
    ((Real.hasDerivAt_rpow_const (p := x - 1) (Or.inl ht.1.ne')).const_mul x).congr_deriv
      (by dsimp only [f2]; rw [show x - 1 - 1 = x - 2 by ring]; ring)
  have hi2 : IntervalIntegrable f2 volume 0 1 :=
    (continuous_const.mul (Real.continuous_rpow_const (by linarith))).intervalIntegrable 0 1
  have hF_real : ∀ t ∈ Icc (0 : ℝ) 1, Fc (t : ℂ) = (f0 t : ℂ) := fun t ht => by
    dsimp only [Fc, f0]; exact (Complex.ofReal_cpow ht.1 x).symm
  have hFc_cont : ∀ R : ℝ, 0 ≤ R → ContinuousOn Fc (uIcc (0 : ℝ) 1 ×ℂ uIcc 0 R) :=
    fun R _ => continuousOn_fc_f0 x hx R
  have hFc_diff : ∀ R : ℝ, 0 < R → DifferentiableOn ℂ Fc (Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioo 0 R) := by
    intro R _ z hz
    have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz.1.1)
    exact (differentiableAt_cpow_const_slitPlane hslit (x : ℂ)).differentiableWithinAt
  have hFc_growth : ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im → ‖Fc z‖ ≤ C * (1 + ‖z‖ ^ K) :=
    ⟨1, by norm_num, Nat.ceil x, fun z _ _ => by
      dsimp only [Fc]; rw [Complex.norm_cpow_real, one_mul]
      exact rpow_le_one_add_pow_ceil ‖z‖ x (norm_nonneg z) (by linarith)⟩
  let K : ℕ := Nat.ceil x + 1
  let Cd : ℝ := 2 ^ (x / 2) * x + 1 + 2 ^ K + 1
  have hdiff_bound : ∃ C : ℝ, 0 ≤ C ∧ ∃ K' : ℕ, 1 ≤ K' ∧ ∀ v : ℝ, 0 < v →
      |(Fc (1 + (v : ℂ) * Complex.I) - Fc ((v : ℂ) * Complex.I)).im| ≤ C * (v + v ^ K') := by
    refine ⟨Cd, by dsimp only [Cd]; positivity, K, by omega, fun v hv => ?_⟩
    rw [Complex.sub_im]
    refine (abs_sub _ _).trans ?_
    by_cases hv1 : v ≤ 1
    · have h1 : |(Fc (1 + (v : ℂ) * Complex.I)).im| ≤ 2 ^ (x / 2) * x * v := by
        dsimp only [Fc]; rw [im_fc0_one_add_mul_I, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        have hbase : (1 + v ^ 2) ^ (x / 2) ≤ 2 ^ (x / 2) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
        have hsin : |Real.sin (x * Real.arctan v)| ≤ x * v := by
          have ha := Real.abs_sin_le_abs (x := x * Real.arctan v)
          have hb : 0 ≤ x * Real.arctan v := mul_nonneg (by linarith) (Real.arctan_nonneg.mpr hv.le)
          rw [abs_of_nonneg hb] at ha
          exact ha.trans (mul_le_mul_of_nonneg_left (arctan_bounds v hv.le).2 (by linarith))
        have hmul := mul_le_mul hbase hsin (abs_nonneg _) (by positivity)
        linarith
      have h2 : |(Fc ((v : ℂ) * Complex.I)).im| ≤ v := by
        dsimp only [Fc]
        refine (Complex.abs_im_le_norm _).trans ?_
        rw [norm_fc0_mul_I x v hv]
        calc
          v ^ x ≤ v ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hv hv1 (by linarith)
          _ = v := Real.rpow_one v
      have hvK : 0 ≤ v ^ K := pow_nonneg hv.le K
      have hpos1 : 0 ≤ 2 ^ (x / 2) * x := by positivity
      have hpos2 : 0 ≤ (2 : ℝ) ^ K := by positivity
      dsimp only [Cd]
      nlinarith
    · have hv1' : 1 ≤ v := le_of_not_ge hv1
      have h1 : |(Fc (1 + (v : ℂ) * Complex.I)).im| ≤ 2 ^ K * v ^ K := by
        dsimp only [Fc]
        refine (Complex.abs_im_le_norm _).trans ?_
        rw [Complex.norm_cpow_real, norm_one_add_mul_I]
        have hsq : Real.sqrt (1 + v ^ 2) ≤ 2 * v := by
          rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
        have hxK : x ≤ (K : ℝ) := by
          have : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
          dsimp only [K]; push_cast; linarith
        calc
          (Real.sqrt (1 + v ^ 2)) ^ x ≤ (2 * v) ^ x := Real.rpow_le_rpow (Real.sqrt_nonneg _) hsq (by linarith)
          _ ≤ (2 * v) ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hxK
          _ = 2 ^ K * v ^ K := by rw [Real.rpow_natCast, mul_pow]
      have h2 : |(Fc ((v : ℂ) * Complex.I)).im| ≤ v ^ K := by
        dsimp only [Fc]
        refine (Complex.abs_im_le_norm _).trans ?_
        rw [norm_fc0_mul_I x v hv]
        have hxK : x ≤ (K : ℝ) := by
          have : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
          dsimp only [K]; push_cast; linarith
        simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hv1' hxK
      have hvK : 0 ≤ v ^ K := pow_nonneg hv.le K
      dsimp only [Cd]
      have hpos1 : 0 ≤ 2 ^ (x / 2) * x := by positivity
      have hpos2 : 0 ≤ (2 : ℝ) ^ K := by positivity
      nlinarith
  have hr_cont : ContinuousOn (fun v : ℝ => (Fc (1 + (v : ℂ) * Complex.I)).im) (Ioi 0) :=
    (continuous_im_fc0_one_add_mul_I x (by linarith)).continuousOn
  have hl_cont : ContinuousOn (fun v : ℝ => (Fc ((v : ℂ) * Complex.I)).im) (Ioi 0) :=
    continuousOn_im_fc0_mul_I x
  have hdiff_cont : ContinuousOn (fun v : ℝ => (Fc (1 + (v : ℂ) * Complex.I) - Fc ((v : ℂ) * Complex.I)).im) (Ioi 0) :=
    (hr_cont.sub hl_cont).congr (fun v _ => by simp [Complex.sub_im])
  have hAP1 := abel_plana_error M hM Fc f0 f1 f2 hc0 hc1 hd01 hd12 hi2
    hF_real hFc_cont hFc_diff hFc_growth hdiff_bound hr_cont hl_cont
  have hAP2 := abel_plana_error (M + 1) (by omega) Fc f0 f1 f2 hc0 hc1 hd01 hd12 hi2
    hF_real hFc_cont hFc_diff hFc_growth hdiff_bound hr_cont hl_cont
  rw [hAP1, hAP2, ← mul_sub]
  congr 1
  have hint1 := abel_plana_integrable_term M hM
    (fun v => (Fc (1 + (v : ℂ) * Complex.I) - Fc ((v : ℂ) * Complex.I)).im) hdiff_cont hdiff_bound
  have hint2 := abel_plana_integrable_term (M + 1) (by omega)
    (fun v => (Fc (1 + (v : ℂ) * Complex.I) - Fc ((v : ℂ) * Complex.I)).im) hdiff_cont hdiff_bound
  rw [← MeasureTheory.integral_sub hint1 hint2]
  congr 1; funext v; dsimp only [Fc, W_ap]; ring

lemma abel_plana_diff_f2 (M : ℕ) (hM : 0 < M) (x : ℝ) (hx : 4 ≤ x) :
    trapezoidal_integral (fun t : ℝ => t ^ x * Real.log t ^ 2) M 0 1 -
      trapezoidal_integral (fun t : ℝ => t ^ x * Real.log t ^ 2) (M + 1) 0 1 =
    2 * ∫ v in Ioi (0 : ℝ),
      ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2 -
        ((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im * W_ap M v := by
  have htrap : trapezoidal_integral (fun t : ℝ => t ^ x * Real.log t ^ 2) M 0 1 -
      trapezoidal_integral (fun t : ℝ => t ^ x * Real.log t ^ 2) (M + 1) 0 1 =
      trapezoidal_error (fun t : ℝ => t ^ x * Real.log t ^ 2) M 0 1 -
      trapezoidal_error (fun t : ℝ => t ^ x * Real.log t ^ 2) (M + 1) 0 1 := by
    dsimp only [trapezoidal_error]; ring
  rw [htrap]
  let Fc : ℂ → ℂ := fun z => z ^ (x : ℂ) * (Complex.log z) ^ 2
  let F := fun (p A B C t : ℝ) => t ^ p * (A * Real.log t ^ 2 + B * Real.log t + C)
  let f0 : ℝ → ℝ := F x 1 0 0
  let f1 : ℝ → ℝ := F (x - 1) x 2 0
  let f2 : ℝ → ℝ := F (x - 2) (x * (x - 1)) (4 * x - 2) 2
  have hf0_eq : (fun t : ℝ => t ^ x * Real.log t ^ 2) = f0 := by
    funext t; dsimp only [f0, F]; ring
  rw [hf0_eq]
  have hc0 : ContinuousOn f0 (Icc 0 1) := PowerSumCurvatureRegion.contF x 1 0 0 (by linarith)
  have hc1 : ContinuousOn f1 (Icc 0 1) := PowerSumCurvatureRegion.contF (x - 1) x 2 0 (by linarith)
  have hd01 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f0 (f1 t) t := fun t ht => by
    simpa [f0, f1, F] using PowerSumCurvatureRegion.derivF x 1 0 0 t ht.1
  have hd12 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f1 (f2 t) t := fun t ht => by
    have hd := PowerSumCurvatureRegion.derivF (x - 1) x 2 0 t ht.1
    exact hd.congr_deriv (by dsimp only [f2, F]; rw [show x - 1 - 1 = x - 2 by ring]; ring)
  have hi2 : IntervalIntegrable f2 volume 0 1 := PowerSumCurvatureRegion.intF (x - 2) _ _ _ (by linarith)
  have hF_real : ∀ t ∈ Icc (0 : ℝ) 1, Fc (t : ℂ) = (f0 t : ℂ) := by
    intro t ht
    dsimp only [Fc, f0, F]
    by_cases ht0 : t = 0
    · subst ht0
      have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by linarith)
      simp [Complex.zero_cpow hxC, Real.zero_rpow (by linarith : x ≠ 0)]
    · rw [← Complex.ofReal_cpow ht.1 x, ← Complex.ofReal_log ht.1]
      push_cast; ring
  have hFc_cont : ∀ R : ℝ, 0 ≤ R → ContinuousOn Fc (uIcc (0 : ℝ) 1 ×ℂ uIcc 0 R) :=
    fun R _ => continuousOn_fc_f2 x hx R
  have hFc_diff : ∀ R : ℝ, 0 < R → DifferentiableOn ℂ Fc (Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioo 0 R) := by
    intro R _ z hz
    have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz.1.1)
    have hd1 := differentiableAt_cpow_const_slitPlane hslit (x : ℂ)
    have hd2 := (Complex.hasDerivAt_log hslit).differentiableAt.pow 2
    exact (hd1.mul hd2).differentiableWithinAt
  let K : ℕ := Nat.ceil x + 1
  have hFc_growth_all : ∀ z : ℂ, ‖Fc z‖ ≤ (4 + 2 * π ^ 2) * (1 + ‖z‖ ^ K) := by
    intro z
    by_cases hz0 : z = 0
    · subst hz0; dsimp only [Fc]
      have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by linarith)
      rw [Complex.zero_cpow hxC, zero_mul, norm_zero]
      positivity
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      dsimp only [Fc]
      rw [norm_mul, norm_pow, Complex.norm_cpow_real]
      have hlog := norm_clog_le_abs_log_add_pi z
      have hsq : ‖Complex.log z‖ ^ 2 ≤ 2 * Real.log ‖z‖ ^ 2 + 2 * π ^ 2 := by
        have h3 := pow_le_pow_left₀ (norm_nonneg _) hlog 2
        have h4 : (|Real.log ‖z‖| + π) ^ 2 ≤ 2 * |Real.log ‖z‖| ^ 2 + 2 * π ^ 2 := by
          nlinarith [sq_nonneg (|Real.log ‖z‖| - π)]
        rw [sq_abs] at h4; exact h3.trans h4
      have hlsq := log_sq_le_inv_add ‖z‖ hzn
      have hrpow_le_K : ∀ q : ℝ, 0 ≤ q → q ≤ (K : ℝ) → ‖z‖ ^ q ≤ 1 + ‖z‖ ^ K := by
        intro q hq0 hqK
        by_cases hle1 : ‖z‖ ≤ 1
        · linarith [Real.rpow_le_one hzn.le hle1 hq0, pow_nonneg hzn.le K]
        · have h1' : 1 ≤ ‖z‖ := le_of_not_ge hle1
          have := Real.rpow_le_rpow_of_exponent_le h1' hqK
          rw [Real.rpow_natCast] at this; linarith
      have hceil : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
      have hbd1 : ‖z‖ ^ x * Real.log ‖z‖ ^ 2 ≤ 2 * (1 + ‖z‖ ^ K) := by
        have h1 : ‖z‖ ^ x * Real.log ‖z‖ ^ 2 ≤ (11 / 20) * (‖z‖ ^ (x - 1) + ‖z‖ ^ (x + 1)) := by
          have ha : ‖z‖ ^ x * ‖z‖⁻¹ = ‖z‖ ^ (x - 1) := by
            rw [Real.rpow_sub hzn, Real.rpow_one, div_eq_mul_inv]
          have hb : ‖z‖ ^ x * ‖z‖ = ‖z‖ ^ (x + 1) := by
            rw [Real.rpow_add hzn, Real.rpow_one]
          have hm := mul_le_mul_of_nonneg_left hlsq (Real.rpow_nonneg hzn.le x)
          nlinarith [hm, ha, hb]
        have hle_m1 := hrpow_le_K (x - 1) (by linarith) (by dsimp only [K]; push_cast; linarith)
        have hle_p1 := hrpow_le_K (x + 1) (by linarith) (by dsimp only [K]; push_cast; linarith)
        nlinarith [pow_nonneg hzn.le K]
      have hbd2 := hrpow_le_K x (by linarith) (by dsimp only [K]; push_cast; linarith)
      have hm := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hzn.le x)
      nlinarith [hm, hbd1, hbd2, Real.pi_pos, pow_nonneg hzn.le K]
  have hFc_growth : ∃ C : ℝ, 0 ≤ C ∧ ∃ K' : ℕ, ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im → ‖Fc z‖ ≤ C * (1 + ‖z‖ ^ K') :=
    ⟨4 + 2 * π ^ 2, by positivity, K, fun z _ _ => hFc_growth_all z⟩
  let Cd : ℝ := 2 ^ (x / 2) + 2 + (π / 2) ^ 2 + (4 + 2 * π ^ 2) * (2 ^ K + 3)
  have hdiff_bound : ∃ C : ℝ, 0 ≤ C ∧ ∃ K' : ℕ, 1 ≤ K' ∧ ∀ v : ℝ, 0 < v →
      |(Fc (1 + (v : ℂ) * Complex.I) - Fc ((v : ℂ) * Complex.I)).im| ≤ C * (v + v ^ K') := by
    refine ⟨Cd, by dsimp only [Cd]; positivity, K, by omega, fun v hv => ?_⟩
    rw [Complex.sub_im]
    refine (abs_sub _ _).trans ?_
    by_cases hv1 : v ≤ 1
    · have h1 : |(Fc (1 + (v : ℂ) * Complex.I)).im| ≤ 2 ^ (x / 2) * v := by
        dsimp only [Fc]
        refine (Complex.abs_im_le_norm _).trans ?_
        rw [norm_mul, norm_pow, Complex.norm_cpow_real, norm_one_add_mul_I, clog_one_add_mul_I,
          Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one]
        have hlogsq : (1 / 2 * Real.log (1 + v ^ 2)) * (1 / 2 * Real.log (1 + v ^ 2)) +
            Real.arctan v * Real.arctan v ≤ v ^ 2 := by
          simpa [sq] using norm_clog_one_add_mul_I_sq_le v hv.le
        have hbase : Real.sqrt (1 + v ^ 2) ^ x ≤ 2 ^ (x / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * x = x / 2 by ring]
          exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
        have hv2 : v ^ 2 ≤ v := by nlinarith
        have h2p : 0 ≤ (2 : ℝ) ^ (x / 2) := by positivity
        calc
          Real.sqrt (1 + v ^ 2) ^ x *
              ((1 / 2 * Real.log (1 + v ^ 2)) * (1 / 2 * Real.log (1 + v ^ 2)) + Real.arctan v * Real.arctan v)
            ≤ 2 ^ (x / 2) * v ^ 2 := mul_le_mul hbase hlogsq (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) h2p
          _ ≤ 2 ^ (x / 2) * v := mul_le_mul_of_nonneg_left hv2 h2p
      have h2 : |(Fc ((v : ℂ) * Complex.I)).im| ≤ (2 + (π / 2) ^ 2) * v := by
        dsimp only [Fc]
        refine (Complex.abs_im_le_norm _).trans ?_
        rw [norm_fc2_mul_I x v hv]
        have hlsq := log_sq_le_inv_add v hv
        have hvx1 : v ^ (x - 1) ≤ v := by
          calc
            v ^ (x - 1) ≤ v ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hv hv1 (by linarith)
            _ = v := Real.rpow_one v
        have hvx : v ^ x ≤ v := by
          calc
            v ^ x ≤ v ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hv hv1 (by linarith)
            _ = v := Real.rpow_one v
        have hprod : v ^ x * Real.log v ^ 2 ≤ 2 * v := by
          have ha : v ^ x * v⁻¹ = v ^ (x - 1) := by rw [Real.rpow_sub hv, Real.rpow_one, div_eq_mul_inv]
          have hb : v ^ x * v ≤ v := by nlinarith [hvx, hv]
          have hm := mul_le_mul_of_nonneg_left hlsq (Real.rpow_nonneg hv.le x)
          nlinarith [hm, ha, hb, hvx1]
        nlinarith [hvx, sq_nonneg (π / 2)]
      have hvK : 0 ≤ v ^ K := pow_nonneg hv.le K
      have hpos1 : 0 ≤ (2 : ℝ) ^ (x / 2) + 2 + (π / 2) ^ 2 := by positivity
      have hpos3 : 0 ≤ (4 + 2 * π ^ 2) * (2 ^ K + 3) := by positivity
      dsimp only [Cd]
      nlinarith
    · have hv1' : 1 ≤ v := le_of_not_ge hv1
      have hvK1 : 1 ≤ v ^ K := one_le_pow₀ hv1'
      have h1 : |(Fc (1 + (v : ℂ) * Complex.I)).im| ≤ (4 + 2 * π ^ 2) * (1 + 2 ^ K) * v ^ K := by
        refine (Complex.abs_im_le_norm _).trans ((hFc_growth_all _).trans ?_)
        have hzn : ‖1 + (v : ℂ) * Complex.I‖ ≤ 2 * v := by
          rw [norm_one_add_mul_I, Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
        have hpow : ‖1 + (v : ℂ) * Complex.I‖ ^ K ≤ 2 ^ K * v ^ K := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hzn K
        nlinarith [show (0 : ℝ) ≤ 4 + 2 * π ^ 2 by positivity]
      have h2 : |(Fc ((v : ℂ) * Complex.I)).im| ≤ (4 + 2 * π ^ 2) * 2 * v ^ K := by
        refine (Complex.abs_im_le_norm _).trans ((hFc_growth_all _).trans ?_)
        have hzn : ‖(v : ℂ) * Complex.I‖ = v := by simp [abs_of_pos hv]
        rw [hzn]
        nlinarith [show (0 : ℝ) ≤ 4 + 2 * π ^ 2 by positivity]
      dsimp only [Cd]
      have hpos1 : 0 ≤ (2 : ℝ) ^ (x / 2) + 2 + (π / 2) ^ 2 := by positivity
      have hpos3 : 0 ≤ (4 + 2 * π ^ 2) * (2 ^ K + 3) := by positivity
      have hvK0 : 0 ≤ v ^ K := pow_nonneg hv.le K
      nlinarith
  have hr_cont : ContinuousOn (fun v : ℝ => (Fc (1 + (v : ℂ) * Complex.I)).im) (Ioi 0) :=
    (continuous_im_fc2_one_add_mul_I x (by linarith)).continuousOn
  have hl_cont : ContinuousOn (fun v : ℝ => (Fc ((v : ℂ) * Complex.I)).im) (Ioi 0) :=
    continuousOn_im_fc2_mul_I x
  have hdiff_cont : ContinuousOn (fun v : ℝ => (Fc (1 + (v : ℂ) * Complex.I) - Fc ((v : ℂ) * Complex.I)).im) (Ioi 0) :=
    (hr_cont.sub hl_cont).congr (fun v _ => by simp [Complex.sub_im])
  have hAP1 := abel_plana_error M hM Fc f0 f1 f2 hc0 hc1 hd01 hd12 hi2
    hF_real hFc_cont hFc_diff hFc_growth hdiff_bound hr_cont hl_cont
  have hAP2 := abel_plana_error (M + 1) (by omega) Fc f0 f1 f2 hc0 hc1 hd01 hd12 hi2
    hF_real hFc_cont hFc_diff hFc_growth hdiff_bound hr_cont hl_cont
  rw [hAP1, hAP2, ← mul_sub]
  congr 1
  have hint1 := abel_plana_integrable_term M hM
    (fun v => (Fc (1 + (v : ℂ) * Complex.I) - Fc ((v : ℂ) * Complex.I)).im) hdiff_cont hdiff_bound
  have hint2 := abel_plana_integrable_term (M + 1) (by omega)
    (fun v => (Fc (1 + (v : ℂ) * Complex.I) - Fc ((v : ℂ) * Complex.I)).im) hdiff_cont hdiff_bound
  rw [← MeasureTheory.integral_sub hint1 hint2]
  congr 1; funext v; dsimp only [Fc, W_ap]; ring


/-! ### Pointwise lower bounds on `(0, pi/x)` and `W_ap` bounds -/

lemma mul_cos_le_sin_on_Icc (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ π) :
    t * Real.cos t ≤ Real.sin t := by
  let g : ℝ → ℝ := fun s => Real.sin s - s * Real.cos s
  have hgd : ∀ s : ℝ, HasDerivAt g (s * Real.sin s) s := by
    intro s
    have h1 := Real.hasDerivAt_sin s
    have h2 := (hasDerivAt_id s).mul (Real.hasDerivAt_cos s)
    exact (h1.sub h2).congr_deriv (by simp)
  have hmono : MonotoneOn g (Icc 0 π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 π)
    · exact fun s _ => (hgd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hgd s).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Icc 0 π := interior_subset hs
      rw [(hgd s).deriv]
      exact mul_nonneg hs'.1 (Real.sin_nonneg_of_nonneg_of_le_pi hs'.1 hs'.2)
  have hle := hmono ⟨le_refl 0, Real.pi_pos.le⟩ ⟨ht0, ht1⟩ ht0
  dsimp only [g] at hle
  simp at hle
  linarith

lemma sin_div_antitone (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ π) :
    Real.sin b / b ≤ Real.sin a / a := by
  let g : ℝ → ℝ := fun s => Real.sin s / s
  have hgd : ∀ s ∈ Ioc (0 : ℝ) π, HasDerivAt g ((s * Real.cos s - Real.sin s) / s ^ 2) s := by
    intro s hs
    have h1 := (Real.hasDerivAt_sin s).div (hasDerivAt_id s) hs.1.ne'
    exact h1.congr_deriv (by simp; ring)
  have hanti : AntitoneOn g (Ioc 0 π) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 π)
    · exact fun s hs => (hgd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hgd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Ioc 0 π := interior_subset hs
      rw [(hgd s hs').deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [mul_cos_le_sin_on_Icc s hs'.1.le hs'.2]) (sq_nonneg s)
  exact hanti ⟨ha, hab.trans hb⟩ ⟨ha.trans_le hab, hb⟩ hab

lemma im_fc0_lower_on_Ioc (x v : ℝ) (hx : 9 / 2 ≤ x) (hv0 : 0 < v) (hv : v ≤ π / x) :
    (4 / 5 : ℝ) * Real.sin (x * v) ≤ ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ)).im := by
  rw [im_fc0_one_add_mul_I]
  have hx0 : 0 < x := by linarith
  have hpi := Real.pi_lt_d4
  have hv_ub : v ≤ 7 / 10 := by
    have : π / x ≤ (3.1416 : ℝ) / (9 / 2) := div_le_div₀ (by norm_num) hpi.le (by norm_num) hx
    linarith
  have hat := arctan_bounds v hv0.le
  have hθ0 : 0 < Real.arctan v := Real.arctan_pos.mpr hv0
  have hxv : x * v ≤ π := (le_div_iff₀' hx0).mp hv
  have hxθ : x * Real.arctan v ≤ x * v := mul_le_mul_of_nonneg_left hat.2 hx0.le
  have hsd := sin_div_antitone (x * Real.arctan v) (x * v) (mul_pos hx0 hθ0) hxθ hxv
  have hsin_le : (Real.arctan v / v) * Real.sin (x * v) ≤ Real.sin (x * Real.arctan v) := by
    have h1 := (div_le_div_iff₀ (mul_pos hx0 hv0) (mul_pos hx0 hθ0)).mp hsd
    have h2 : Real.sin (x * v) * Real.arctan v ≤ Real.sin (x * Real.arctan v) * v := by
      have h3 : x * (Real.sin (x * v) * Real.arctan v) ≤ x * (Real.sin (x * Real.arctan v) * v) := by
        linarith
      exact (mul_le_mul_iff_right₀ hx0).mp h3
    rw [div_mul_eq_mul_div, div_le_iff₀ hv0]
    linarith
  have hrat : (4 / 5 : ℝ) ≤ Real.arctan v / v := by
    rw [le_div_iff₀ hv0]
    have h1 : (4 / 5 : ℝ) * v ≤ v - v ^ 3 / 3 := by
      have : v ^ 2 ≤ (7 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hv0.le hv_ub 2
      nlinarith
    linarith [hat.1]
  have hsin_nn : 0 ≤ Real.sin (x * v) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hxv
  have hbase : 1 ≤ (1 + v ^ 2) ^ (x / 2) := Real.one_le_rpow (by nlinarith) (by linarith)
  have hstep1 : (4 / 5 : ℝ) * Real.sin (x * v) ≤ Real.sin (x * Real.arctan v) :=
    (mul_le_mul_of_nonneg_right hrat hsin_nn).trans hsin_le
  have hsinθ_nn : 0 ≤ Real.sin (x * Real.arctan v) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (hxθ.trans hxv)
  calc
    (4 / 5 : ℝ) * Real.sin (x * v) ≤ 1 * Real.sin (x * Real.arctan v) := by linarith
    _ ≤ (1 + v ^ 2) ^ (x / 2) * Real.sin (x * Real.arctan v) := mul_le_mul_of_nonneg_right hbase hsinθ_nn

lemma neg_im_fc2_lower_on_Ioc (x v : ℝ) (hx : 9 / 2 ≤ x) (hv0 : 0 < v) (hv : v ≤ π / x) :
    (1 - 1 / x) * v ^ 2 * Real.sin (x * v) ≤
      -((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2).im := by
  rw [im_fc2_one_add_mul_I]
  have hx0 : 0 < x := by linarith
  let w : ℝ := v ^ 2
  let θ : ℝ := Real.arctan v
  let L : ℝ := 1 / 2 * Real.log (1 + w)
  have hw0 : 0 ≤ w := sq_nonneg v
  have hpi := Real.pi_lt_d4
  have hv_ub : v ≤ 7 / 10 := by
    have : π / x ≤ (3.1416 : ℝ) / (9 / 2) := div_le_div₀ (by norm_num) hpi.le (by norm_num) hx
    linarith
  have hw_ub : w ≤ 49 / 100 := by
    dsimp only [w]
    have : v ^ 2 ≤ (7 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hv0.le hv_ub 2
    linarith
  have hL_bd := log_one_add_bounds w hw0
  have hL0 : 0 ≤ L := by dsimp only [L]; exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hL_hi : L ≤ w / 2 := by dsimp only [L]; linarith [hL_bd.2]
  have hbase_lo : 1 + (x / 2) * (w - w ^ 2 / 2) ≤ (1 + w) ^ (x / 2) := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < 1 + w)]
    have h1 := Real.add_one_le_exp (Real.log (1 + w) * (x / 2))
    have h2 : (x / 2) * (w - w ^ 2 / 2) ≤ Real.log (1 + w) * (x / 2) := by
      have := mul_le_mul_of_nonneg_left hL_bd.1 (show 0 ≤ x / 2 by linarith)
      linarith
    linarith
  have hat := arctan_bounds v hv0.le
  have hθ0 : 0 < θ := Real.arctan_pos.mpr hv0
  have hθ_lo : v * (1 - w / 3) ≤ θ := by dsimp only [θ, w]; linarith [hat.1]
  have hθ2_L2 : w * (1 - 11 / 12 * w) ≤ θ ^ 2 - L ^ 2 := by
    have h1 : (v * (1 - w / 3)) ^ 2 ≤ θ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hv0.le (by linarith)) hθ_lo 2
    have h2 : L ^ 2 ≤ (w / 2) ^ 2 := pow_le_pow_left₀ hL0 hL_hi 2
    have h3 : (v * (1 - w / 3)) ^ 2 = w * (1 - 2 / 3 * w + w ^ 2 / 9) := by dsimp only [w]; ring
    nlinarith [sq_nonneg w, hw0]
  have hxv : x * v ≤ π := (le_div_iff₀' hx0).mp hv
  have hxθ : x * θ ≤ x * v := mul_le_mul_of_nonneg_left hat.2 hx0.le
  have hsin_nn : 0 ≤ Real.sin (x * v) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hxv
  have hsinθ_nn : 0 ≤ Real.sin (x * θ) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (hxθ.trans hxv)
  have htarget_eq : -((1 + v ^ 2) ^ (x / 2) *
      (((1 / 2 * Real.log (1 + v ^ 2)) ^ 2 - Real.arctan v ^ 2) * Real.sin (x * Real.arctan v) +
        2 * (1 / 2 * Real.log (1 + v ^ 2)) * Real.arctan v * Real.cos (x * Real.arctan v))) =
      (1 + w) ^ (x / 2) * ((θ ^ 2 - L ^ 2) * Real.sin (x * θ) - 2 * L * θ * Real.cos (x * θ)) := by
    dsimp only [w, θ, L]; ring
  rw [htarget_eq]
  by_cases hmid : x * θ ≤ π / 2
  · -- Case A: x * theta <= pi / 2
    have hcos_nn : 0 ≤ Real.cos (x * θ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [mul_pos hx0 hθ0, Real.pi_pos], hmid⟩
    have hcos_le : (x * θ) * Real.cos (x * θ) ≤ Real.sin (x * θ) :=
      mul_cos_le_sin_on_Icc (x * θ) (by positivity) (hxθ.trans hxv)
    have h2L : 2 * L * θ * Real.cos (x * θ) ≤ (w / x) * Real.sin (x * θ) := by
      have h1 : 2 * L * (x * θ * Real.cos (x * θ)) ≤ 2 * L * Real.sin (x * θ) :=
        mul_le_mul_of_nonneg_left hcos_le (by linarith)
      have h2 : 2 * L * Real.sin (x * θ) ≤ w * Real.sin (x * θ) :=
        mul_le_mul_of_nonneg_right (by linarith) hsinθ_nn
      have h3 : x * (2 * L * θ * Real.cos (x * θ)) ≤ w * Real.sin (x * θ) := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hx0]; linarith
    have hbr : w * (1 - 1 / x - 11 / 12 * w) * Real.sin (x * θ) ≤
        (θ ^ 2 - L ^ 2) * Real.sin (x * θ) - 2 * L * θ * Real.cos (x * θ) := by
      have h1 := mul_le_mul_of_nonneg_right hθ2_L2 hsinθ_nn
      have h2 : w * (1 - 1 / x - 11 / 12 * w) * Real.sin (x * θ) =
          w * (1 - 11 / 12 * w) * Real.sin (x * θ) - (w / x) * Real.sin (x * θ) := by ring
      linarith
    -- On Case A, v <= 3*pi/(5*x) <= 0.42, so w <= 1/5
    have hw_A : w ≤ 1 / 5 := by
      have h1 : (5 / 6 : ℝ) * v ≤ θ := by nlinarith [hθ_lo, hw_ub, hv0]
      have h2 : (5 / 6 : ℝ) * (9 / 2) * v ≤ π / 2 := by
        have hxa : (9 / 2 : ℝ) * θ ≤ x * θ := mul_le_mul_of_nonneg_right hx hθ0.le
        linarith
      have hv_A : v ≤ 42 / 100 := by linarith [Real.pi_lt_d4]
      dsimp only [w]
      have : v ^ 2 ≤ (42 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hv0.le hv_A 2
      linarith
    have hsd := sin_div_antitone (x * θ) (x * v) (mul_pos hx0 hθ0) hxθ hxv
    have hsin_A : (1 - w / 3) * Real.sin (x * v) ≤ Real.sin (x * θ) := by
      have h1 := (div_le_div_iff₀ (mul_pos hx0 hv0) (mul_pos hx0 hθ0)).mp hsd
      have h2 : Real.sin (x * v) * θ ≤ Real.sin (x * θ) * v := by
        have h3 : x * (Real.sin (x * v) * θ) ≤ x * (Real.sin (x * θ) * v) := by linarith
        exact (mul_le_mul_iff_right₀ hx0).mp h3
      have h3 : v * ((1 - w / 3) * Real.sin (x * v)) ≤ v * Real.sin (x * θ) := by
        have h4 := mul_le_mul_of_nonneg_right hθ_lo hsin_nn
        linarith
      exact (mul_le_mul_iff_right₀ hv0).mp h3
    -- 2D Bernstein certificate for (1 + (x/2)*(w - w^2/2))*(1 - 1/x - 11/12*w)*(1 - w/3) >= 1 - 1/x
    have halg : 1 - 1 / x ≤ (1 + (x / 2) * (w - w ^ 2 / 2)) * (1 - 1 / x - 11 / 12 * w) * (1 - w / 3) := by
      let a : ℝ := x - 9 / 2
      let u : ℝ := 5 * w
      have ha : 0 ≤ a := by dsimp only [a]; linarith
      have hu0 : 0 ≤ u := by dsimp only [u]; linarith
      have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
      have hx_eq : x = 9 / 2 + a := by dsimp only [a]; ring
      have hw_eq : w = u / 5 := by dsimp only [u]; ring
      have hbern : 0 ≤ x * ((1 + (x / 2) * (w - w ^ 2 / 2)) * (1 - 1 / x - 11 / 12 * w) * (1 - w / 3) - (1 - 1 / x)) := by
        have hid : x * ((1 + (x / 2) * (w - w ^ 2 / 2)) * (1 - 1 / x - 11 / 12 * w) * (1 - w / 3) - (1 - 1 / x)) =
            (u / 5) * (
              ((31 / 12 : ℝ) * (1 - u) ^ 3 + 3 * (259 / 160) * u * (1 - u) ^ 2 +
                3 * (3719 / 4800) * u ^ 2 * (1 - u) + (469 / 12000) * u ^ 3) +
              a * ((11 / 4 : ℝ) * (1 - u) ^ 3 + 3 * (491 / 216) * u * (1 - u) ^ 2 +
                3 * (19991 / 10800) * u ^ 2 * (1 - u) + (13303 / 9000) * u ^ 3) +
              a ^ 2 * ((1 / 2 : ℝ) * (1 - u) ^ 3 + 3 * (53 / 120) * u * (1 - u) ^ 2 +
                3 * (4207 / 10800) * u ^ 2 * (1 - u) + (343 / 1000) * u ^ 3)) := by
          rw [hx_eq, hw_eq]
          have h92a : (9 / 2 : ℝ) + a ≠ 0 := by linarith
          field_simp [h92a]
          ring
        rw [hid]; positivity
      have hdiff_nn : 0 ≤ (1 + (x / 2) * (w - w ^ 2 / 2)) * (1 - 1 / x - 11 / 12 * w) * (1 - w / 3) - (1 - 1 / x) :=
        nonneg_of_mul_nonneg_right hbern hx0
      linarith
    have hcoeff_nn : 0 ≤ 1 - 1 / x - 11 / 12 * w := by
      have : 1 / x ≤ 2 / 9 := by rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
      linarith
    have hbase_nn : 0 ≤ 1 + (x / 2) * (w - w ^ 2 / 2) := by
      have : 0 ≤ w - w ^ 2 / 2 := by nlinarith only [hw0, hw_ub]
      positivity
    calc
      (1 - 1 / x) * v ^ 2 * Real.sin (x * v)
        ≤ ((1 + (x / 2) * (w - w ^ 2 / 2)) * (1 - 1 / x - 11 / 12 * w) * (1 - w / 3)) * w * Real.sin (x * v) := by
          dsimp only [w]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right halg hw0) hsin_nn
      _ = (1 + (x / 2) * (w - w ^ 2 / 2)) * (w * (1 - 1 / x - 11 / 12 * w) * ((1 - w / 3) * Real.sin (x * v))) := by ring
      _ ≤ (1 + (x / 2) * (w - w ^ 2 / 2)) * (w * (1 - 1 / x - 11 / 12 * w) * Real.sin (x * θ)) := by
          apply mul_le_mul_of_nonneg_left _ hbase_nn
          exact mul_le_mul_of_nonneg_left hsin_A (mul_nonneg hw0 hcoeff_nn)
      _ ≤ (1 + w) ^ (x / 2) * ((θ ^ 2 - L ^ 2) * Real.sin (x * θ) - 2 * L * θ * Real.cos (x * θ)) := by
          exact mul_le_mul hbase_lo hbr (by positivity) (Real.rpow_nonneg (by positivity) _)
  · -- Case B: pi / 2 < x * theta <= x * v <= pi
    have hmid' : π / 2 ≤ x * θ := le_of_not_ge hmid
    have hcos_np : Real.cos (x * θ) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hmid' (by linarith [hxθ, hxv, Real.pi_pos])
    have h2L_nn : 0 ≤ -(2 * L * θ * Real.cos (x * θ)) := by
      have : 2 * L * θ * Real.cos (x * θ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hcos_np
      linarith
    have hsin_B : Real.sin (x * v) ≤ Real.sin (x * θ) := by
      rw [← Real.sin_pi_sub (x * v), ← Real.sin_pi_sub (x * θ)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    have hbr : w * (1 - 11 / 12 * w) * Real.sin (x * v) ≤
        (θ ^ 2 - L ^ 2) * Real.sin (x * θ) - 2 * L * θ * Real.cos (x * θ) := by
      have h1 : w * (1 - 11 / 12 * w) * Real.sin (x * v) ≤ w * (1 - 11 / 12 * w) * Real.sin (x * θ) :=
        mul_le_mul_of_nonneg_left hsin_B (mul_nonneg hw0 (by linarith))
      have h2 : w * (1 - 11 / 12 * w) * Real.sin (x * θ) ≤ (θ ^ 2 - L ^ 2) * Real.sin (x * θ) :=
        mul_le_mul_of_nonneg_right hθ2_L2 hsinθ_nn
      linarith
    have halg_B : 1 - 1 / x ≤ (1 + (x / 2) * (w - w ^ 2 / 2)) * (1 - 11 / 12 * w) := by
      have h1 : 1 + (9 / 4 : ℝ) * (w - w ^ 2 / 2) ≤ 1 + (x / 2) * (w - w ^ 2 / 2) := by
        have hww : 0 ≤ w - w ^ 2 / 2 := by nlinarith only [hw0, hw_ub]
        nlinarith only [hx, hww]
      have h2 : 1 ≤ (1 + (9 / 4 : ℝ) * (w - w ^ 2 / 2)) * (1 - 11 / 12 * w) := by
        have hdiff : (1 + (9 / 4 : ℝ) * (w - w ^ 2 / 2)) * (1 - 11 / 12 * w) - 1 =
            w * (4 / 3 - 51 / 16 * w + 33 / 32 * w ^ 2) := by ring
        have hquad : 0 ≤ 4 / 3 - 51 / 16 * w + 33 / 32 * w ^ 2 := by
          nlinarith only [hw0, hw_ub, sq_nonneg w]
        nlinarith only [hdiff, mul_nonneg hw0 hquad]
      have h3 : (1 + (9 / 4 : ℝ) * (w - w ^ 2 / 2)) * (1 - 11 / 12 * w) ≤
          (1 + (x / 2) * (w - w ^ 2 / 2)) * (1 - 11 / 12 * w) :=
        mul_le_mul_of_nonneg_right h1 (by linarith only [hw_ub])
      have h4 : 0 ≤ 1 / x := by positivity
      linarith only [h2, h3, h4]
    have hbase_nn : 0 ≤ 1 + (x / 2) * (w - w ^ 2 / 2) := by
      have : 0 ≤ w - w ^ 2 / 2 := by nlinarith only [hw0, hw_ub]
      positivity
    calc
      (1 - 1 / x) * v ^ 2 * Real.sin (x * v)
        ≤ ((1 + (x / 2) * (w - w ^ 2 / 2)) * (1 - 11 / 12 * w)) * w * Real.sin (x * v) := by
          dsimp only [w]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right halg_B hw0) hsin_nn
      _ = (1 + (x / 2) * (w - w ^ 2 / 2)) * (w * (1 - 11 / 12 * w) * Real.sin (x * v)) := by ring
      _ ≤ (1 + w) ^ (x / 2) * ((θ ^ 2 - L ^ 2) * Real.sin (x * θ) - 2 * L * θ * Real.cos (x * θ)) := by
          exact mul_le_mul hbase_lo hbr (by
            have : 0 ≤ 1 - 11 / 12 * w := by linarith only [hw_ub]
            positivity) (Real.rpow_nonneg (by positivity) _)

lemma exp_sub_exp_lower (a b : ℝ) (hab : a ≤ b) :
    (b - a) * Real.exp (-(a + b) / 2) ≤ Real.exp (-a) - Real.exp (-b) := by
  let t : ℝ := (b - a) / 2
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have hsinh : 2 * t ≤ Real.exp t - Real.exp (-t) := by
    let g : ℝ → ℝ := fun s => Real.exp s - Real.exp (-s) - 2 * s
    have hgd : ∀ s : ℝ, HasDerivAt g (Real.exp s + Real.exp (-s) - 2) s := by
      intro s
      have h1 := Real.hasDerivAt_exp s
      have h2 := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
      have h3 := (hasDerivAt_id s).const_mul 2
      exact ((h1.sub h2).sub h3).congr_deriv (by simp)
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun s _ => (hgd s).continuousAt.continuousWithinAt
      · exact fun s _ => (hgd s).differentiableAt.differentiableWithinAt
      · intro s _
        rw [(hgd s).deriv]
        have hp : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
        have hsq : 0 ≤ (Real.exp s - 1) ^ 2 := sq_nonneg _
        have hpos : 0 < Real.exp s := Real.exp_pos s
        nlinarith
    have hle := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
    dsimp only [g] at hle; simp at hle; linarith
  have hmul := mul_le_mul_of_nonneg_right hsinh (Real.exp_nonneg (-(a + b) / 2))
  have he1 : Real.exp t * Real.exp (-(a + b) / 2) = Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; dsimp only [t]; ring
  have he2 : Real.exp (-t) * Real.exp (-(a + b) / 2) = Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; dsimp only [t]; ring
  have h2t : 2 * t = b - a := by dsimp only [t]; ring
  rw [sub_mul, he1, he2, h2t] at hmul
  exact hmul

lemma W_ap_lower_r1 (M : ℕ) (hM : 0 < M) (v : ℝ) (hv : 0 < v) :
    2 * π * v * Real.exp (-2 * π * ((M : ℝ) + 1 / 2) * v) ≤ W_ap M v := by
  let a : ℝ := 2 * π * (M : ℝ) * v
  let b : ℝ := 2 * π * ((M + 1 : ℕ) : ℝ) * v
  have ha : 0 < a := by dsimp only [a]; positivity
  have hab : a ≤ b := by
    dsimp only [a, b]; push_cast
    have h2pv : 0 < 2 * π * v := by positivity
    nlinarith
  have hdecomp : W_ap M v = (Real.exp (-a) - Real.exp (-b)) +
      (Real.exp (-a) / (Real.exp a - 1) - Real.exp (-b) / (Real.exp b - 1)) := by
    have hW1 : W_ap M v = 1 / (Real.exp a - 1) - 1 / (Real.exp b - 1) := rfl
    rw [hW1, Real.exp_neg, Real.exp_neg]
    have ha1 : Real.exp a - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr ha]
    have hb1 : Real.exp b - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr (ha.trans_le hab)]
    have hpa : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
    have hpb : Real.exp b ≠ 0 := (Real.exp_pos b).ne'
    field_simp [ha1, hb1, hpa, hpb]
    ring
  have hrem_nn : 0 ≤ Real.exp (-a) / (Real.exp a - 1) - Real.exp (-b) / (Real.exp b - 1) := by
    have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
    have h2 : 0 < Real.exp a - 1 := by linarith [Real.one_lt_exp_iff.mpr ha]
    have h3 : Real.exp a - 1 ≤ Real.exp b - 1 := by linarith [Real.exp_le_exp.mpr hab]
    linarith [div_le_div₀ (Real.exp_nonneg _) h1 h2 h3]
  have hmain := exp_sub_exp_lower a b hab
  have hba : b - a = 2 * π * v := by dsimp only [a, b]; push_cast; ring
  have hmid : -(a + b) / 2 = -2 * π * ((M : ℝ) + 1 / 2) * v := by dsimp only [a, b]; push_cast; ring
  rw [hba, hmid] at hmain
  linarith

lemma W_ap_lower_r12 (M : ℕ) (hM : 0 < M) (v : ℝ) (hv : 0 < v) :
    2 * π * v * Real.exp (-2 * π * ((M : ℝ) + 1 / 2) * v) +
    4 * π * v * Real.exp (-4 * π * ((M : ℝ) + 1 / 2) * v) ≤ W_ap M v := by
  let a : ℝ := 2 * π * (M : ℝ) * v
  let b : ℝ := 2 * π * ((M + 1 : ℕ) : ℝ) * v
  have ha : 0 < a := by dsimp only [a]; positivity
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; nlinarith [Real.pi_pos, hv]
  have hdecomp : W_ap M v = (Real.exp (-a) - Real.exp (-b)) +
      (Real.exp (-(2 * a)) - Real.exp (-(2 * b))) +
      (Real.exp (-(2 * a)) / (Real.exp a - 1) - Real.exp (-(2 * b)) / (Real.exp b - 1)) := by
    have hW1 : W_ap M v = 1 / (Real.exp a - 1) - 1 / (Real.exp b - 1) := rfl
    have h2a : Real.exp (-(2 * a)) = (Real.exp a)⁻¹ ^ 2 := by
      rw [Real.exp_neg, show 2 * a = ((2 : ℕ) : ℝ) * a by norm_num, Real.exp_nat_mul, inv_pow]
    have h2b : Real.exp (-(2 * b)) = (Real.exp b)⁻¹ ^ 2 := by
      rw [Real.exp_neg, show 2 * b = ((2 : ℕ) : ℝ) * b by norm_num, Real.exp_nat_mul, inv_pow]
    rw [hW1, h2a, h2b, Real.exp_neg, Real.exp_neg]
    have ha1 : Real.exp a - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr ha]
    have hb1 : Real.exp b - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr (ha.trans_le hab)]
    have hpa : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
    have hpb : Real.exp b ≠ 0 := (Real.exp_pos b).ne'
    field_simp [ha1, hb1, hpa, hpb]
    ring
  have hrem_nn : 0 ≤ Real.exp (-(2 * a)) / (Real.exp a - 1) - Real.exp (-(2 * b)) / (Real.exp b - 1) := by
    have h1 : Real.exp (-(2 * b)) ≤ Real.exp (-(2 * a)) := Real.exp_le_exp.mpr (by linarith)
    have h2 : 0 < Real.exp a - 1 := by linarith [Real.one_lt_exp_iff.mpr ha]
    have h3 : Real.exp a - 1 ≤ Real.exp b - 1 := by linarith [Real.exp_le_exp.mpr hab]
    linarith [div_le_div₀ (Real.exp_nonneg _) h1 h2 h3]
  have hm1 := exp_sub_exp_lower a b hab
  have hm2 := exp_sub_exp_lower (2 * a) (2 * b) (by linarith)
  have hba : b - a = 2 * π * v := by dsimp only [a, b]; push_cast; ring
  have hmid : -(a + b) / 2 = -2 * π * ((M : ℝ) + 1 / 2) * v := by dsimp only [a, b]; push_cast; ring
  have hba2 : 2 * b - 2 * a = 4 * π * v := by linarith
  have hmid2 : -(2 * a + 2 * b) / 2 = -4 * π * ((M : ℝ) + 1 / 2) * v := by linarith
  rw [hba, hmid] at hm1
  rw [hba2, hmid2] at hm2
  linarith

lemma one_sub_exp_neg_le_frac (s : ℝ) (hs : 0 ≤ s) :
    1 - Real.exp (-s) ≤ s / (1 + s / 2) := by
  rw [le_div_iff₀ (by linarith : 0 < 1 + s / 2)]
  let g : ℝ → ℝ := fun t => (1 + t / 2) * Real.exp (-t) - (1 - t / 2)
  have hgd : ∀ t : ℝ, HasDerivAt g ((1 / 2) * (1 - (1 + t) * Real.exp (-t))) t := by
    intro t
    have h1 : HasDerivAt (fun r : ℝ => 1 + r / 2) (1 / 2) t :=
      ((hasDerivAt_id t).div_const 2).const_add 1 |>.congr_deriv (by ring)
    have h2 : HasDerivAt (fun r : ℝ => Real.exp (-r)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by simp)
    have h3 : HasDerivAt (fun r : ℝ => 1 - r / 2) (-1 / 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const 2)).congr_deriv (by ring)
    exact ((h1.mul h2).sub h3).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hgd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hgd t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hgd t).deriv]
      have h1 : (1 + t) * Real.exp (-t) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos t)]
        linarith [Real.add_one_le_exp t]
      linarith
  have hle := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hs) hs
  dsimp only [g] at hle; simp at hle
  linarith

lemma W_ap_upper_tail (M : ℕ) (hM : 0 < M) (v : ℝ) (hv : 0 < v) :
    W_ap M v ≤ Real.exp (-2 * π * (M : ℝ) * v) * (2 * π * v / (1 + π * v)) /
      (1 - Real.exp (-2 * π * (M : ℝ) * v)) ^ 2 := by
  let a : ℝ := 2 * π * (M : ℝ) * v
  let d : ℝ := 2 * π * v
  have ha : 0 < a := by dsimp only [a]; positivity
  have hd : 0 < d := by dsimp only [d]; positivity
  have h1a : 0 < 1 - Real.exp (-a) := by linarith [Real.exp_lt_one_iff.mpr (show -a < 0 by linarith)]
  have h1ad : 0 < 1 - Real.exp (-(a + d)) := by linarith [Real.exp_lt_one_iff.mpr (show -(a + d) < 0 by linarith)]
  have hW_eq : W_ap M v = Real.exp (-a) * (1 - Real.exp (-d)) /
      ((1 - Real.exp (-a)) * (1 - Real.exp (-(a + d)))) := by
    have hM1 : 2 * π * ((M + 1 : ℕ) : ℝ) * v = a + d := by dsimp only [a, d]; push_cast; ring
    have hW1 : W_ap M v = 1 / (Real.exp a - 1) - 1 / (Real.exp (a + d) - 1) := by
      dsimp only [W_ap]; rw [hM1]
    rw [hW1]
    have ha' : Real.exp a - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr ha]
    have hab' : Real.exp a * Real.exp d - 1 ≠ 0 := by
      rw [← Real.exp_add]; linarith [Real.one_lt_exp_iff.mpr (show 0 < a + d by linarith)]
    have hpa : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
    have hpd : Real.exp d ≠ 0 := (Real.exp_pos d).ne'
    have h1a' : 1 - (Real.exp a)⁻¹ ≠ 0 := by rw [← Real.exp_neg]; exact h1a.ne'
    have h1ad' : 1 - (Real.exp a * Real.exp d)⁻¹ ≠ 0 := by rw [← Real.exp_add, ← Real.exp_neg]; exact h1ad.ne'
    rw [Real.exp_neg, Real.exp_neg, Real.exp_neg, Real.exp_add]
    field_simp [ha', hab', hpa, hpd, h1a', h1ad']
    ring
  rw [hW_eq]
  have hnum : Real.exp (-a) * (1 - Real.exp (-d)) ≤ Real.exp (-a) * (d / (1 + d / 2)) :=
    mul_le_mul_of_nonneg_left (one_sub_exp_neg_le_frac d hd.le) (Real.exp_nonneg _)
  have hden : (1 - Real.exp (-a)) ^ 2 ≤ (1 - Real.exp (-a)) * (1 - Real.exp (-(a + d))) := by
    rw [sq]
    apply mul_le_mul_of_nonneg_left _ h1a.le
    linarith [Real.exp_le_exp.mpr (show -(a + d) ≤ -a by linarith)]
  have hstep := div_le_div₀ (by positivity) hnum (sq_pos_of_pos h1a) hden
  refine hstep.trans_eq ?_
  have h1 : -a = -2 * π * (M : ℝ) * v := by dsimp only [a]; ring
  have h2 : d / (1 + d / 2) = 2 * π * v / (1 + π * v) := by dsimp only [d]; ring_nf
  rw [h1, h2]

lemma W_ap_upper_iv (M : ℕ) (hM : 4 ≤ M) (v : ℝ) (hv : 0 < v) :
    W_ap M v ≤ 2 * π * Real.exp (-2 * π * (M : ℝ) * v) *
      (v + (9 / 4 : ℝ) / (2 * π * (M : ℝ)) + 1 / ((2 * π * (M : ℝ)) ^ 2 * v)) := by
  let B : ℝ := 2 * π * (M : ℝ)
  have hB : 0 < B := by dsimp only [B]; positivity
  let a : ℝ := B * v
  let d : ℝ := 2 * π * v
  have ha : 0 < a := mul_pos hB hv
  have hd : 0 < d := by dsimp only [d]; positivity
  have h1a : 0 < 1 - Real.exp (-a) := by linarith [Real.exp_lt_one_iff.mpr (show -a < 0 by linarith)]
  have h1ad : 0 < 1 - Real.exp (-(a + d)) := by linarith [Real.exp_lt_one_iff.mpr (show -(a + d) < 0 by linarith)]
  have hW_eq : W_ap M v = Real.exp (-a) * (1 - Real.exp (-d)) *
      (1 / (1 - Real.exp (-a))) * (1 / (1 - Real.exp (-(a + d)))) := by
    have hM1 : 2 * π * ((M + 1 : ℕ) : ℝ) * v = a + d := by dsimp only [a, d, B]; push_cast; ring
    have hW1 : W_ap M v = 1 / (Real.exp a - 1) - 1 / (Real.exp (a + d) - 1) := by
      dsimp only [W_ap]; rw [hM1]
    rw [hW1]
    have ha' : Real.exp a - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr ha]
    have hab' : Real.exp a * Real.exp d - 1 ≠ 0 := by
      rw [← Real.exp_add]; linarith [Real.one_lt_exp_iff.mpr (show 0 < a + d by linarith)]
    have hpa : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
    have hpd : Real.exp d ≠ 0 := (Real.exp_pos d).ne'
    have h1a' : 1 - (Real.exp a)⁻¹ ≠ 0 := by rw [← Real.exp_neg]; exact h1a.ne'
    have h1ad' : 1 - (Real.exp a * Real.exp d)⁻¹ ≠ 0 := by rw [← Real.exp_add, ← Real.exp_neg]; exact h1ad.ne'
    rw [Real.exp_neg, Real.exp_neg, Real.exp_neg, Real.exp_add]
    field_simp [ha', hab', hpa, hpd, h1a', h1ad']
    ring
  have hinv_le : ∀ s : ℝ, 0 < s → 1 / (1 - Real.exp (-s)) ≤ 1 + 1 / s := by
    intro s hs
    have h1s : 0 < 1 - Real.exp (-s) := by linarith [Real.exp_lt_one_iff.mpr (show -s < 0 by linarith)]
    have h2 : 1 / (1 - Real.exp (-s)) = 1 + 1 / (Real.exp s - 1) := by
      have h1s' : 1 - (Real.exp s)⁻¹ ≠ 0 := by rw [← Real.exp_neg]; exact h1s.ne'
      rw [Real.exp_neg]
      have hps : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
      have hs1 : Real.exp s - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hs]
      field_simp [hps, hs1, h1s']; ring
    rw [h2]
    have hge : s ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
    linarith [one_div_le_one_div_of_le hs hge]
  have hd_le : 1 - Real.exp (-d) ≤ d := by linarith [Real.add_one_le_exp (-d)]
  have hb1 := hinv_le a ha
  have hb2 := hinv_le (a + d) (by linarith)
  have hprod : W_ap M v ≤ Real.exp (-a) * d * (1 + 1 / a) * (1 + 1 / (a + d)) := by
    rw [hW_eq]
    have h0 : 0 ≤ 1 - Real.exp (-d) := by linarith [Real.exp_lt_one_iff.mpr (show -d < 0 by linarith)]
    have hstep1 : Real.exp (-a) * (1 - Real.exp (-d)) ≤ Real.exp (-a) * d :=
      mul_le_mul_of_nonneg_left hd_le (Real.exp_nonneg _)
    have hstep2 : Real.exp (-a) * (1 - Real.exp (-d)) * (1 / (1 - Real.exp (-a))) ≤
        Real.exp (-a) * d * (1 + 1 / a) :=
      mul_le_mul hstep1 hb1 (by positivity) (by positivity)
    exact mul_le_mul hstep2 hb2 (by positivity) (by positivity)
  refine hprod.trans ?_
  have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have had_eq : a + d = 2 * π * ((M : ℝ) + 1) * v := by dsimp only [a, d, B]; ring
  have hcomb : d * (1 + 1 / a) * (1 + 1 / (a + d)) ≤
      2 * π * (v + (9 / 4 : ℝ) / B + 1 / (B ^ 2 * v)) := by
    have h1 : 1 / a + 1 / (a + d) ≤ (9 / 4 : ℝ) / (B * v) := by
      have ha' : 1 / a = 1 / (B * v) := rfl
      have h1a_le : 1 / (a + d) ≤ 1 / (B * v) := by
        rw [← ha']; exact one_div_le_one_div_of_le ha (by linarith)
      have hsum : 1 / a + 1 / (a + d) ≤ 2 / (B * v) := by
        rw [ha', show (2 : ℝ) / (B * v) = 1 / (B * v) + 1 / (B * v) by ring]
        linarith
      exact hsum.trans (div_le_div_of_nonneg_right (by norm_num) (mul_pos hB hv).le)
    have h2 : 1 / (a * (a + d)) ≤ 1 / (B ^ 2 * v ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      dsimp only [a]; nlinarith [hd]
    have hexp : d * (1 + 1 / a) * (1 + 1 / (a + d)) =
        2 * π * (v + v * (1 / a + 1 / (a + d)) + v * (1 / (a * (a + d)))) := by
      dsimp only [d]; field_simp [ha.ne', (show a + d ≠ 0 by linarith)]; ring
    rw [hexp]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ht1 : v * (1 / a + 1 / (a + d)) ≤ (9 / 4 : ℝ) / B := by
      have := mul_le_mul_of_nonneg_left h1 hv.le
      refine this.trans_eq ?_
      field_simp [hB.ne', hv.ne']
    have ht2 : v * (1 / (a * (a + d))) ≤ 1 / (B ^ 2 * v) := by
      have := mul_le_mul_of_nonneg_left h2 hv.le
      refine this.trans_eq ?_
      field_simp [hB.ne', hv.ne']
    linarith
  have hrew : Real.exp (-a) * d * (1 + 1 / a) * (1 + 1 / (a + d)) =
      Real.exp (-a) * (d * (1 + 1 / a) * (1 + 1 / (a + d))) := by ring
  rw [hrew]
  calc
    Real.exp (-a) * (d * (1 + 1 / a) * (1 + 1 / (a + d)))
      ≤ Real.exp (-a) * (2 * π * (v + (9 / 4 : ℝ) / B + 1 / (B ^ 2 * v))) :=
        mul_le_mul_of_nonneg_left hcomb (Real.exp_nonneg _)
    _ = 2 * π * Real.exp (-2 * π * (M : ℝ) * v) *
        (v + (9 / 4 : ℝ) / (2 * π * (M : ℝ)) + 1 / ((2 * π * (M : ℝ)) ^ 2 * v)) := by
        dsimp only [a, B]; ring_nf


/-! ### Closed-form integrals `J_1`, `J_3`, shifted exponentials, and zero-Gamma `iv0`/`iv2` bounds -/

lemma integral_J1 (c : ℝ) (hc : 0 < c) :
    (∫ u in (0 : ℝ)..π, u * Real.sin u * Real.exp (-c * u)) =
      2 * c / (c ^ 2 + 1) ^ 2 * (1 + Real.exp (-c * π)) + π / (c ^ 2 + 1) * Real.exp (-c * π) := by
  let s := c ^ 2 + 1
  have hs : s ≠ 0 := by dsimp only [s]; positivity
  let F : ℝ → ℝ := fun u =>
    Real.exp (-c * u) *
      ((-c * u / s - (c ^ 2 - 1) / s ^ 2) * Real.sin u + (-u / s - 2 * c / s ^ 2) * Real.cos u)
  have hFd : ∀ u : ℝ, HasDerivAt F (u * Real.sin u * Real.exp (-c * u)) u := by
    intro u
    have he : HasDerivAt (fun t : ℝ => Real.exp (-c * t)) (-c * Real.exp (-c * u)) u :=
      ((Real.hasDerivAt_exp (-c * u)).comp u ((hasDerivAt_id u).const_mul (-c))).congr_deriv (by simp; ring)
    have hA : HasDerivAt (fun t : ℝ => -c * t / s - (c ^ 2 - 1) / s ^ 2) (-c / s) u :=
      ((((hasDerivAt_id u).const_mul (-c)).div_const s).sub_const _).congr_deriv (by ring)
    have hB : HasDerivAt (fun t : ℝ => -t / s - 2 * c / s ^ 2) (-1 / s) u :=
      (((hasDerivAt_id u).neg.div_const s).sub_const _).congr_deriv (by ring)
    have hbr := (hA.mul (Real.hasDerivAt_sin u)).add (hB.mul (Real.hasDerivAt_cos u))
    have hs' : c ^ 2 + 1 ≠ 0 := by positivity
    exact (he.mul hbr).congr_deriv (by simp only [Pi.add_apply, Pi.mul_apply]; dsimp only [s]; field_simp [hs']; ring)
  have h := integral_eq_sub_of_hasDerivAt (fun u _ => hFd u)
    ((by fun_prop : Continuous fun u : ℝ => u * Real.sin u * Real.exp (-c * u)).intervalIntegrable 0 π)
  rw [h]
  dsimp only [F, s]
  simp only [Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero, mul_zero, Real.exp_zero]
  have hs' : c ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hs']
  ring

lemma integral_J3 (c : ℝ) (hc : 0 < c) :
    (∫ u in (0 : ℝ)..π, u ^ 3 * Real.sin u * Real.exp (-c * u)) =
      24 * c * (c ^ 2 - 1) / (c ^ 2 + 1) ^ 4 * (1 + Real.exp (-c * π)) +
      (π ^ 3 / (c ^ 2 + 1) + 6 * π ^ 2 * c / (c ^ 2 + 1) ^ 2 + 6 * π * (3 * c ^ 2 - 1) / (c ^ 2 + 1) ^ 3) *
        Real.exp (-c * π) := by
  let s := c ^ 2 + 1
  have hs : s ≠ 0 := by dsimp only [s]; positivity
  let A : ℝ → ℝ := fun u =>
    -(c / s) * u ^ 3 - 3 * (c ^ 2 - 1) / s ^ 2 * u ^ 2 -
      6 * c * (c ^ 2 - 3) / s ^ 3 * u - 6 * (c ^ 4 - 6 * c ^ 2 + 1) / s ^ 4
  let B : ℝ → ℝ := fun u =>
    -(1 / s) * u ^ 3 - 6 * c / s ^ 2 * u ^ 2 -
      6 * (3 * c ^ 2 - 1) / s ^ 3 * u - 24 * c * (c ^ 2 - 1) / s ^ 4
  let F : ℝ → ℝ := fun u => Real.exp (-c * u) * (A u * Real.sin u + B u * Real.cos u)
  have hFd : ∀ u : ℝ, HasDerivAt F (u ^ 3 * Real.sin u * Real.exp (-c * u)) u := by
    intro u
    have he : HasDerivAt (fun t : ℝ => Real.exp (-c * t)) (-c * Real.exp (-c * u)) u :=
      ((Real.hasDerivAt_exp (-c * u)).comp u ((hasDerivAt_id u).const_mul (-c))).congr_deriv (by simp; ring)
    have hAd : HasDerivAt A (-(3 * c / s) * u ^ 2 - 6 * (c ^ 2 - 1) / s ^ 2 * u - 6 * c * (c ^ 2 - 3) / s ^ 3) u := by
      have h3 := (hasDerivAt_pow 3 u).const_mul (-(c / s))
      have h2 := (hasDerivAt_pow 2 u).const_mul (3 * (c ^ 2 - 1) / s ^ 2)
      have h1 := (hasDerivAt_id u).const_mul (6 * c * (c ^ 2 - 3) / s ^ 3)
      exact (((h3.sub h2).sub h1).sub_const _).congr_deriv (by ring)
    have hBd : HasDerivAt B (-(3 / s) * u ^ 2 - 12 * c / s ^ 2 * u - 6 * (3 * c ^ 2 - 1) / s ^ 3) u := by
      have h3 := (hasDerivAt_pow 3 u).const_mul (-(1 / s))
      have h2 := (hasDerivAt_pow 2 u).const_mul (6 * c / s ^ 2)
      have h1 := (hasDerivAt_id u).const_mul (6 * (3 * c ^ 2 - 1) / s ^ 3)
      exact (((h3.sub h2).sub h1).sub_const _).congr_deriv (by ring)
    have hbr := (hAd.mul (Real.hasDerivAt_sin u)).add (hBd.mul (Real.hasDerivAt_cos u))
    have hs' : c ^ 2 + 1 ≠ 0 := by positivity
    exact (he.mul hbr).congr_deriv (by simp only [Pi.add_apply, Pi.mul_apply]; dsimp only [A, B, s]; field_simp [hs']; ring)
  have h := integral_eq_sub_of_hasDerivAt (fun u _ => hFd u)
    ((by fun_prop : Continuous fun u : ℝ => u ^ 3 * Real.sin u * Real.exp (-c * u)).intervalIntegrable 0 π)
  rw [h]
  dsimp only [F, A, B, s]
  simp only [Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero, mul_zero, Real.exp_zero]
  have hs' : c ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hs']
  ring

lemma integral_shifted_u1_Ioi (a lam : ℝ) (hlam : 0 < lam) :
    (∫ t in Ioi (0 : ℝ), (a + t) * Real.exp (-lam * t)) = a / lam + 1 / lam ^ 2 := by
  have heq : (fun t : ℝ => (a + t) * Real.exp (-lam * t)) =
      fun t => a * (t ^ 0 * Real.exp (-lam * t)) + t ^ 1 * Real.exp (-lam * t) := by
    funext t; ring
  rw [heq, MeasureTheory.integral_add
    ((integrableOn_pow_mul_exp_neg_Ioi 0 lam hlam).const_mul a)
    (integrableOn_pow_mul_exp_neg_Ioi 1 lam hlam),
    MeasureTheory.integral_const_mul,
    integral_Ioi_pow_mul_exp_neg 0 lam hlam, integral_Ioi_pow_mul_exp_neg 1 lam hlam]
  norm_num [Nat.factorial]
  ring

lemma integral_shifted_u3_Icc (a T lam : ℝ) (hlam : 0 < lam) :
    (∫ t in (0 : ℝ)..T, (a + t) ^ 3 * Real.exp (-lam * t)) =
      (a ^ 3 / lam + 3 * a ^ 2 / lam ^ 2 + 6 * a / lam ^ 3 + 6 / lam ^ 4) -
      Real.exp (-lam * T) *
        ((a + T) ^ 3 / lam + 3 * (a + T) ^ 2 / lam ^ 2 + 6 * (a + T) / lam ^ 3 + 6 / lam ^ 4) := by
  let F : ℝ → ℝ := fun t =>
    -Real.exp (-lam * t) *
      ((a + t) ^ 3 / lam + 3 * (a + t) ^ 2 / lam ^ 2 + 6 * (a + t) / lam ^ 3 + 6 / lam ^ 4)
  have hFd : ∀ t : ℝ, HasDerivAt F ((a + t) ^ 3 * Real.exp (-lam * t)) t := by
    intro t
    have he : HasDerivAt (fun r : ℝ => -Real.exp (-lam * r)) (lam * Real.exp (-lam * t)) t :=
      (((Real.hasDerivAt_exp (-lam * t)).comp t ((hasDerivAt_id t).const_mul (-lam))).neg).congr_deriv (by simp; ring)
    have ha : HasDerivAt (fun r : ℝ => a + r) 1 t := (hasDerivAt_id t).const_add a
    have h3 := ((hasDerivAt_pow 3 (a + t)).comp t ha).div_const lam
    have h2 := (((hasDerivAt_pow 2 (a + t)).comp t ha).const_mul 3).div_const (lam ^ 2)
    have h1 := (ha.const_mul 6).div_const (lam ^ 3)
    have hP := ((h3.add h2).add h1).add_const (6 / lam ^ 4)
    exact (he.mul hP).congr_deriv (by simp only [Pi.add_apply, Function.comp_apply, Nat.cast_ofNat]; field_simp [hlam.ne']; ring)
  have h := integral_eq_sub_of_hasDerivAt (fun t _ => hFd t)
    ((by fun_prop : Continuous fun t : ℝ => (a + t) ^ 3 * Real.exp (-lam * t)).intervalIntegrable 0 T)
  rw [h]
  dsimp only [F]
  simp only [mul_zero, Real.exp_zero, add_zero]
  ring

lemma integral_shifted_u3_Ioi (a lam : ℝ) (hlam : 0 < lam) :
    (∫ t in Ioi (0 : ℝ), (a + t) ^ 3 * Real.exp (-lam * t)) =
      a ^ 3 / lam + 3 * a ^ 2 / lam ^ 2 + 6 * a / lam ^ 3 + 6 / lam ^ 4 := by
  have heq : (fun t : ℝ => (a + t) ^ 3 * Real.exp (-lam * t)) =
      fun t => a ^ 3 * (t ^ 0 * Real.exp (-lam * t)) + (3 * a ^ 2) * (t ^ 1 * Real.exp (-lam * t)) +
        (3 * a) * (t ^ 2 * Real.exp (-lam * t)) + t ^ 3 * Real.exp (-lam * t) := by
    funext t; ring
  have i0 := (integrableOn_pow_mul_exp_neg_Ioi 0 lam hlam).const_mul (a ^ 3)
  have i1 := (integrableOn_pow_mul_exp_neg_Ioi 1 lam hlam).const_mul (3 * a ^ 2)
  have i2 := (integrableOn_pow_mul_exp_neg_Ioi 2 lam hlam).const_mul (3 * a)
  have i3 := integrableOn_pow_mul_exp_neg_Ioi 3 lam hlam
  rw [heq, integral_add4_fun i0 i1 i2 i3,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_Ioi_pow_mul_exp_neg 0 lam hlam, integral_Ioi_pow_mul_exp_neg 1 lam hlam,
    integral_Ioi_pow_mul_exp_neg 2 lam hlam, integral_Ioi_pow_mul_exp_neg 3 lam hlam]
  norm_num [Nat.factorial]
  ring

/-- Zero-Gamma Young-inequality bound for `∫_0^∞ v^(m+r) e^(-B v) dv`. -/
lemma integral_rpow_exp_neg_le (m : ℕ) (r B : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hB : 0 < B) :
    IntegrableOn (fun v : ℝ => v ^ ((m : ℝ) + r) * Real.exp (-B * v)) (Ioi 0) volume ∧
    (∫ v in Ioi (0 : ℝ), v ^ ((m : ℝ) + r) * Real.exp (-B * v)) ≤
      (Nat.factorial m : ℝ) * ((m : ℝ) + 1) ^ r / B ^ ((m : ℝ) + r + 1) := by
  let s : ℝ := ((m : ℝ) + 1) / B
  have hs : 0 < s := by dsimp only [s]; positivity
  have hmaj : IntegrableOn (fun v : ℝ =>
      s ^ r * ((1 - r) * (v ^ m * Real.exp (-B * v)) + (r / s) * (v ^ (m + 1) * Real.exp (-B * v))))
      (Ioi 0) volume := by
    have i1 := (integrableOn_pow_mul_exp_neg_Ioi m B hB).const_mul (1 - r)
    have i2 := (integrableOn_pow_mul_exp_neg_Ioi (m + 1) B hB).const_mul (r / s)
    exact (i1.add i2).const_mul (s ^ r)
  have hpw : ∀ v ∈ Ioi (0 : ℝ),
      v ^ ((m : ℝ) + r) * Real.exp (-B * v) ≤
      s ^ r * ((1 - r) * (v ^ m * Real.exp (-B * v)) + (r / s) * (v ^ (m + 1) * Real.exp (-B * v))) := by
    intro v hv
    have hv0 : 0 < v := hv
    have hy : (v / s) ^ r ≤ (1 - r) + r * (v / s) := by
      have h := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 - r by linarith) hr0
        (show (0 : ℝ) ≤ 1 by norm_num) (div_nonneg hv0.le hs.le) (by ring)
      simpa using h
    have hvr : v ^ r ≤ s ^ r * ((1 - r) + r * (v / s)) := by
      have h1 : v ^ r = s ^ r * (v / s) ^ r := by
        rw [Real.div_rpow hv0.le hs.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hs r).ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg hs.le r)
    have hsplit : v ^ ((m : ℝ) + r) = v ^ m * v ^ r := by
      rw [Real.rpow_add hv0, Real.rpow_natCast]
    rw [hsplit]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvr (pow_nonneg hv0.le m)) (Real.exp_nonneg (-B * v))
    refine hmul.trans_eq ?_
    rw [pow_succ]; ring
  have hint : IntegrableOn (fun v : ℝ => v ^ ((m : ℝ) + r) * Real.exp (-B * v)) (Ioi 0) volume := by
    have hmeas : AEStronglyMeasurable (fun v : ℝ => v ^ ((m : ℝ) + r) * Real.exp (-B * v))
        (volume.restrict (Ioi 0)) := by
      have hc : Continuous (fun v : ℝ => v ^ ((m : ℝ) + r) * Real.exp (-B * v)) :=
        (Real.continuous_rpow_const (by positivity)).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      exact hc.aestronglyMeasurable
    refine hmaj.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hv) _) (Real.exp_nonneg _))]
    exact hpw v hv
  refine ⟨hint, ?_⟩
  have hle := setIntegral_mono_on hint hmaj measurableSet_Ioi hpw
  have heval : (∫ v in Ioi (0 : ℝ),
      s ^ r * ((1 - r) * (v ^ m * Real.exp (-B * v)) + (r / s) * (v ^ (m + 1) * Real.exp (-B * v)))) =
      (Nat.factorial m : ℝ) * ((m : ℝ) + 1) ^ r / B ^ ((m : ℝ) + r + 1) := by
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add
      ((integrableOn_pow_mul_exp_neg_Ioi m B hB).const_mul (1 - r))
      ((integrableOn_pow_mul_exp_neg_Ioi (m + 1) B hB).const_mul (r / s)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_Ioi_pow_mul_exp_neg m B hB, integral_Ioi_pow_mul_exp_neg (m + 1) B hB]
    have hfac : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hs_r : s ^ r = ((m : ℝ) + 1) ^ r / B ^ r := by
      dsimp only [s]; exact Real.div_rpow (by positivity) hB.le r
    have hB_pow : B ^ ((m : ℝ) + r + 1) = B ^ (m + 1) * B ^ r := by
      rw [show (m : ℝ) + r + 1 = ((m + 1 : ℕ) : ℝ) + r by push_cast; ring,
        Real.rpow_add hB, Real.rpow_natCast]
    rw [hfac, hs_r, hB_pow]
    dsimp only [s]
    have hBr : B ^ r ≠ 0 := (Real.rpow_pos_of_pos hB r).ne'
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hB.ne', hBr, hm1]
    ring
  exact hle.trans_eq heval

lemma exp_le_one_add_two_mul (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 5 / 4) :
    Real.exp y ≤ 1 + 2 * y := by
  have hc : ConvexOn ℝ (Icc 0 (5 / 4)) Real.exp := convexOn_exp.subset (subset_univ _) (convex_Icc 0 (5 / 4))
  let t : ℝ := y / (5 / 4)
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith
  have h1t : 0 ≤ 1 - t := by linarith
  have hcomb : (1 - t) * (0 : ℝ) + t * (5 / 4) = y := by dsimp only [t]; ring
  have hcv := hc.2 ⟨le_refl 0, by norm_num⟩ ⟨by norm_num, le_refl (5 / 4)⟩ h1t ht0 (by ring)
  simp only [smul_eq_mul, hcomb, Real.exp_zero] at hcv
  have he54 : Real.exp (5 / 4 : ℝ) ≤ 7 / 2 := by
    -- (5/4) = 3 * (5/12), use exp_pos_bounds_5 at 5/12 <= 1/2!
    have hb := (exp_pos_bounds_5 (5 / 12) (by norm_num) (by norm_num)).2
    have h3 : Real.exp (5 / 4 : ℝ) = (Real.exp (5 / 12 : ℝ)) ^ 3 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [h3]
    have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) hb 3
    have hnum : (1 + 5 / 12 + (5 / 12 : ℝ) ^ 2 / 2 + (5 / 12) ^ 3 / 6 +
        (5 / 12) ^ 4 / 24 + (5 / 12) ^ 5 / 120 + (5 / 12) ^ 6 / 360) ^ 3 ≤ 7 / 2 := by norm_num
    exact hpow.trans hnum
  have : (1 - t) * 1 + t * Real.exp (5 / 4) ≤ (1 - t) * 1 + t * (7 / 2) := by gcongr
  have heq : (1 - t) * 1 + t * (7 / 2) = 1 + 2 * y := by dsimp only [t]; ring
  linarith

lemma exp_nine_fourth_le (y ymax K : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ ymax) (hym : 0 < ymax)
    (hK1 : 1 ≤ K) (hKmax : Real.exp (9 / 4 * ymax) ≤ K * (1 + 3 * ymax)) :
    Real.exp (9 / 4 * y) ≤ K * (1 + 3 * y) := by
  have hc : ConvexOn ℝ (Icc 0 (9 / 4 * ymax)) Real.exp :=
    convexOn_exp.subset (subset_univ _) (convex_Icc 0 (9 / 4 * ymax))
  let t : ℝ := y / ymax
  have ht0 : 0 ≤ t := div_nonneg hy0 hym.le
  have ht1 : t ≤ 1 := (div_le_one hym).mpr hy
  have h1t : 0 ≤ 1 - t := by linarith
  have hcomb : (1 - t) * (0 : ℝ) + t * (9 / 4 * ymax) = 9 / 4 * y := by
    dsimp only [t]; field_simp [hym.ne']; ring
  have hcv := hc.2 ⟨le_refl 0, by linarith⟩ ⟨by linarith, le_refl _⟩ h1t ht0 (by ring)
  simp only [smul_eq_mul, hcomb, Real.exp_zero] at hcv
  have h1 : (1 - t) * 1 + t * Real.exp (9 / 4 * ymax) ≤ (1 - t) * K + t * (K * (1 + 3 * ymax)) := by
    have ha : (1 - t) * 1 ≤ (1 - t) * K := mul_le_mul_of_nonneg_left hK1 h1t
    have hb : t * Real.exp (9 / 4 * ymax) ≤ t * (K * (1 + 3 * ymax)) := mul_le_mul_of_nonneg_left hKmax ht0
    linarith
  have heq : (1 - t) * K + t * (K * (1 + 3 * ymax)) = K * (1 + 3 * y) := by
    dsimp only [t]; field_simp [hym.ne']; ring
  linarith


/-- Single term step monotonicity for `k -> k + 1` in `iv0` / `iv2`. -/
lemma iv_term_mono_nat (k0 k : ℕ) (hk : k0 ≤ k) (s : ℤ) (hs_lo : (0 : ℤ) ≤ (k0 : ℤ) + s) (hs_hi : s ≤ 2)
    (r B : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hB_lo : 8 * π ≤ B) (hB_x : (π / 2) * ((k : ℝ) + r) ≤ B)
    (hk0_ge : 4 ≤ k0) :
    let m := ((k : ℤ) + s).toNat
    let m0 := ((k0 : ℤ) + s).toNat
    (Nat.factorial m : ℝ) * ((m : ℝ) + 1) ^ r / (((k : ℝ) + r) * B ^ ((k : ℝ) + r)) ≤
      (Nat.factorial m0 : ℝ) * ((m0 : ℝ) + 1) ^ r / (((k0 : ℝ) + r) * B ^ ((k0 : ℝ) + r)) := by
  have hB : 0 < B := by linarith [Real.pi_pos]
  induction k, hk using Nat.le_induction with
  | base => exact le_refl _
  | succ n hn ih =>
    have hB_n : (π / 2) * ((n : ℝ) + r) ≤ B := by
      have : (n : ℝ) + r ≤ ((n + 1 : ℕ) : ℝ) + r := by push_cast; linarith
      linarith [mul_le_mul_of_nonneg_left this (show 0 ≤ π / 2 by positivity)]
    have hstep : ((Nat.factorial (((n + 1 : ℕ) : ℤ) + s).toNat : ℝ) *
          (((((n + 1 : ℕ) : ℤ) + s).toNat : ℝ) + 1) ^ r / ((((n + 1 : ℕ) : ℝ) + r) * B ^ ((((n + 1 : ℕ) : ℝ) + r)))) ≤
        (Nat.factorial ((n : ℤ) + s).toNat : ℝ) *
          ((((n : ℤ) + s).toNat : ℝ) + 1) ^ r / (((n : ℝ) + r) * B ^ ((n : ℝ) + r)) := by
      let m := ((n : ℤ) + s).toNat
      have hm_eq : (((n + 1 : ℕ) : ℤ) + s).toNat = m + 1 := by
        dsimp only [m]; omega
      rw [hm_eq]
      have hfac : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hB_succ : B ^ (((n + 1 : ℕ) : ℝ) + r) = B * B ^ ((n : ℝ) + r) := by
        rw [show ((n + 1 : ℕ) : ℝ) + r = 1 + ((n : ℝ) + r) by push_cast; ring,
          Real.rpow_add hB, Real.rpow_one]
      have hnr : 0 < (n : ℝ) + r := by
        have : (4 : ℝ) ≤ n := by exact_mod_cast (hk0_ge.trans hn)
        linarith
      have hnr1 : (n : ℝ) + r ≤ ((n + 1 : ℕ) : ℝ) + r := by push_cast; linarith
      have hm_le : (m : ℝ) + 2 ≤ B := by
        have hm_nat : (m : ℝ) ≤ (n : ℝ) + 2 := by
          have : m ≤ n + 2 := by dsimp only [m]; omega
          exact_mod_cast this
        by_cases hn16 : n ≤ 16
        · have : (n : ℝ) ≤ 16 := by exact_mod_cast hn16
          linarith [Real.pi_gt_d4]
        · have hn16' : (16 : ℝ) ≤ n := by exact_mod_cast (show 16 ≤ n by omega)
          have hpi := Real.pi_gt_d4
          have h1 : (n : ℝ) + 4 ≤ (π / 2) * (n : ℝ) := by nlinarith
          have h2 : (π / 2) * (n : ℝ) ≤ B := by
            have : (n : ℝ) ≤ (n : ℝ) + r := by linarith
            nlinarith [Real.pi_pos]
          linarith
      have hpow_ratio : (((m + 1 : ℕ) : ℝ) + 1) ^ r ≤ ((m : ℝ) + 1) ^ r * (((m : ℝ) + 2) / ((m : ℝ) + 1)) := by
        have h1 : (((m + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) = ((m : ℝ) + 2) / ((m : ℝ) + 1) := by
          push_cast; ring
        have hge1 : 1 ≤ ((m : ℝ) + 2) / ((m : ℝ) + 1) := (one_le_div (by positivity)).mpr (by linarith)
        have hr_le : (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ r ≤ ((m : ℝ) + 2) / ((m : ℝ) + 1) := by
          calc
            (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ r ≤ (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hge1 hr1
            _ = ((m : ℝ) + 2) / ((m : ℝ) + 1) := Real.rpow_one _
        have hmul := mul_le_mul_of_nonneg_left hr_le (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) r)
        rw [← Real.mul_rpow (by positivity) (by positivity),
          mul_div_cancel₀ _ (by positivity : ((m : ℝ) + 1) ≠ 0)] at hmul
        simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hmul
      have hnum_le : (Nat.factorial (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) ^ r ≤
          B * ((Nat.factorial m : ℝ) * ((m : ℝ) + 1) ^ r) := by
        rw [hfac]
        calc
          ((m : ℝ) + 1) * (Nat.factorial m : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) ^ r
            ≤ ((m : ℝ) + 1) * (Nat.factorial m : ℝ) * (((m : ℝ) + 1) ^ r * (((m : ℝ) + 2) / ((m : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hpow_ratio (by positivity)
          _ = ((m : ℝ) + 2) * ((Nat.factorial m : ℝ) * ((m : ℝ) + 1) ^ r) := by
              field_simp [(show (m : ℝ) + 1 ≠ 0 by positivity)]
          _ ≤ B * ((Nat.factorial m : ℝ) * ((m : ℝ) + 1) ^ r) :=
              mul_le_mul_of_nonneg_right hm_le (by positivity)
      rw [hB_succ]
      have hden_le : (((n : ℝ) + r) * (B * B ^ ((n : ℝ) + r))) ≤ (((n + 1 : ℕ) : ℝ) + r) * (B * B ^ ((n : ℝ) + r)) :=
        mul_le_mul_of_nonneg_right hnr1 (by positivity)
      calc
        (Nat.factorial (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) ^ r / ((((n + 1 : ℕ) : ℝ) + r) * (B * B ^ ((n : ℝ) + r)))
          ≤ (B * ((Nat.factorial m : ℝ) * ((m : ℝ) + 1) ^ r)) / ((((n : ℝ) + r) * (B * B ^ ((n : ℝ) + r)))) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_le
        _ = (Nat.factorial m : ℝ) * ((m : ℝ) + 1) ^ r / (((n : ℝ) + r) * B ^ ((n : ℝ) + r)) := by
            have hBr : B ^ ((n : ℝ) + r) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
            field_simp [hB.ne', hnr.ne', hBr]
    exact hstep.trans (ih hB_n)

/-- Decreasing in `r` at fixed `k0 <= 9` and `s <= 2` when `B >= 8*pi`. -/
lemma iv_term_antitone_r (k0 : ℕ) (hk0_lo : 4 ≤ k0) (hk0_hi : k0 ≤ 9) (s : ℤ) (_hs_lo : (0 : ℤ) ≤ (k0 : ℤ) + s) (hs_hi : s ≤ 2)
    (r0 r B : ℝ) (hr0 : 0 ≤ r0) (hr : r0 ≤ r) (hB_lo : 8 * π ≤ B) :
    let m0 := ((k0 : ℤ) + s).toNat
    (Nat.factorial m0 : ℝ) * ((m0 : ℝ) + 1) ^ r / (((k0 : ℝ) + r) * B ^ ((k0 : ℝ) + r)) ≤
      (Nat.factorial m0 : ℝ) * ((m0 : ℝ) + 1) ^ r0 / (((k0 : ℝ) + r0) * B ^ ((k0 : ℝ) + r0)) := by
  dsimp only
  let m0 := ((k0 : ℤ) + s).toNat
  have hB : 0 < B := by linarith [Real.pi_pos]
  have hm1_le_B : (m0 : ℝ) + 1 ≤ B := by
    have : m0 ≤ 11 := by dsimp only [m0]; omega
    have : (m0 : ℝ) ≤ 11 := by exact_mod_cast this
    linarith [Real.pi_gt_d4]
  have hrew : ∀ q : ℝ, (Nat.factorial m0 : ℝ) * ((m0 : ℝ) + 1) ^ q / (((k0 : ℝ) + q) * B ^ ((k0 : ℝ) + q)) =
      ((Nat.factorial m0 : ℝ) / B ^ (k0 : ℝ)) * ((((m0 : ℝ) + 1) / B) ^ q / ((k0 : ℝ) + q)) := by
    intro q
    rw [Real.rpow_add hB, Real.div_rpow (by positivity) hB.le q]
    have hBk : B ^ (k0 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
    have hBq : B ^ q ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
    field_simp [hBk, hBq]
  rw [hrew r, hrew r0]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hbase_le : ((m0 : ℝ) + 1) / B ≤ 1 := (div_le_one hB).mpr hm1_le_B
  have hnum := rpow_antitone_of_le_one (((m0 : ℝ) + 1) / B) r0 r (by positivity) hbase_le hr
  have hk0_pos : 0 < (k0 : ℝ) + r0 := by
    have : (4 : ℝ) ≤ k0 := by exact_mod_cast hk0_lo
    linarith
  exact div_le_div₀ (by positivity) hnum hk0_pos (by linarith)

/-- Master `c^3 * iv0` bound for all `M >= 4`, `x >= k0 + r0`, `x <= 4*M`. -/
lemma iv0_c3_bound (M : ℕ) (hM : 4 ≤ M) (x : ℝ) (hx45 : 9 / 2 ≤ x) (hxM : x ≤ 4 * (M : ℝ))
    (k0 : ℕ) (hk0_lo : 4 ≤ k0) (hk0_hi : k0 ≤ 8) (r0 : ℝ) (hr0_0 : 0 ≤ r0) (_hr0_1 : r0 ≤ 1)
    (hx_lo : (k0 : ℝ) + r0 ≤ x) (C_iv0 : ℝ)
    (hC_eq : ∀ (k' : ℕ) (r' : ℝ), (k' = k0 ∧ r' = r0) ∨ (k' = k0 + 1 ∧ r' = 0) →
      let B0 : ℝ := 8 * (31415 / 10000 : ℝ)
      ((Nat.factorial (k' + 1) : ℝ) * ((k' : ℝ) + 2) ^ r' +
       (9 / 4 : ℝ) * (Nat.factorial k' : ℝ) * ((k' : ℝ) + 1) ^ r' +
       (Nat.factorial (k' - 1) : ℝ) * (k' : ℝ) ^ r') / (((k' : ℝ) + r') * B0 ^ ((k' : ℝ) + r' - 1)) ≤ C_iv0) :
    let B : ℝ := 2 * π * (M : ℝ)
    let c : ℝ := B / x
    let h : ℝ := 2 * π / x
    c ^ 3 * ((x / h) * ∫ v in Ioi (0 : ℝ),
      |(((v : ℂ) * Complex.I) ^ (x : ℂ)).im| * W_ap M v) ≤ C_iv0 := by
  dsimp only
  let B : ℝ := 2 * π * (M : ℝ)
  let c : ℝ := B / x
  let h : ℝ := 2 * π / x
  have hB : 0 < B := by dsimp only [B]; positivity
  have hx0 : 0 < x := by linarith
  have hB_lo : 8 * π ≤ B := by
    have : (4 : ℝ) ≤ M := by exact_mod_cast hM
    dsimp only [B]; nlinarith [Real.pi_pos]
  let k : ℕ := Nat.floor x
  let r : ℝ := x - (k : ℝ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le hx0.le)
  have hr1 : r ≤ 1 := by
    have : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    dsimp only [r]; linarith
  have hxk : x = (k : ℝ) + r := by dsimp only [r]; ring
  have hk4 : 4 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hB_x : (π / 2) * ((k : ℝ) + r) ≤ B := by rw [← hxk]; dsimp only [B]; nlinarith [Real.pi_pos, hxM]
  -- Bound the integral via W_ap_upper_iv and integral_rpow_exp_neg_le
  have hi_p1 := integral_rpow_exp_neg_le (k + 1) r B hr0 hr1 hB
  have hi_0 := integral_rpow_exp_neg_le k r B hr0 hr1 hB
  have hi_m1 := integral_rpow_exp_neg_le (k - 1) r B hr0 hr1 hB
  have hmaj : IntegrableOn (fun v : ℝ =>
      2 * π * (v ^ (((k + 1 : ℕ) : ℝ) + r) * Real.exp (-B * v) +
        ((9 / 4 : ℝ) / B) * (v ^ ((k : ℝ) + r) * Real.exp (-B * v)) +
        (1 / B ^ 2) * (v ^ (((k - 1 : ℕ) : ℝ) + r) * Real.exp (-B * v)))) (Ioi 0) volume := by
    exact ((hi_p1.1.add (hi_0.1.const_mul _)).add (hi_m1.1.const_mul _)).const_mul (2 * π)
  have hpw : ∀ v ∈ Ioi (0 : ℝ),
      |(((v : ℂ) * Complex.I) ^ (x : ℂ)).im| * W_ap M v ≤
      2 * π * (v ^ (((k + 1 : ℕ) : ℝ) + r) * Real.exp (-B * v) +
        ((9 / 4 : ℝ) / B) * (v ^ ((k : ℝ) + r) * Real.exp (-B * v)) +
        (1 / B ^ 2) * (v ^ (((k - 1 : ℕ) : ℝ) + r) * Real.exp (-B * v))) := by
    intro v hv
    have hv0 : 0 < v := hv
    have him : |(((v : ℂ) * Complex.I) ^ (x : ℂ)).im| ≤ v ^ x := by
      refine (Complex.abs_im_le_norm _).trans_eq (norm_fc0_mul_I x v hv0)
    have hW := W_ap_upper_iv M hM v hv0
    have h1 := mul_le_mul him hW (W_ap_nonneg M (by omega) v hv0) (Real.rpow_nonneg hv0.le x)
    refine h1.trans_eq ?_
    have hp1 : v ^ x * v = v ^ (((k + 1 : ℕ) : ℝ) + r) := by
      rw [hxk, show ((k + 1 : ℕ) : ℝ) + r = ((k : ℝ) + r) + 1 by push_cast; ring]
      conv_rhs => rw [Real.rpow_add hv0, Real.rpow_one]
    have hm1 : v ^ x * (1 / (B ^ 2 * v)) = (1 / B ^ 2) * v ^ (((k - 1 : ℕ) : ℝ) + r) := by
      rw [hxk, show ((k - 1 : ℕ) : ℝ) + r = ((k : ℝ) + r) - 1 by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring]
      conv_rhs => rw [Real.rpow_sub hv0, Real.rpow_one]
      field_simp [hB.ne', hv0.ne']
    have h2pi : -2 * π * (M : ℝ) * v = -B * v := by dsimp only [B]; ring
    rw [h2pi]
    dsimp only [B]
    have hmul : v ^ x * (2 * π * Real.exp (-B * v) * (v + (9 / 4 : ℝ) / B + 1 / (B ^ 2 * v))) =
        2 * π * (v ^ x * v * Real.exp (-B * v) + (9 / 4 : ℝ) / B * (v ^ x * Real.exp (-B * v)) +
          v ^ x * (1 / (B ^ 2 * v)) * Real.exp (-B * v)) := by ring
    dsimp only [B] at hmul hp1 hm1
    rw [hmul, hp1, hm1, ← hxk]
    ring
  have hint_lhs : IntegrableOn (fun v : ℝ => |(((v : ℂ) * Complex.I) ^ (x : ℂ)).im| * W_ap M v) (Ioi 0) volume := by
    have hc1 : ContinuousOn (fun v : ℝ => |(((v : ℂ) * Complex.I) ^ (x : ℂ)).im|) (Ioi 0) :=
      continuous_abs.comp_continuousOn (continuousOn_im_fc0_mul_I x)
    have hcW : ContinuousOn (W_ap M) (Ioi 0) := continuousOn_W_ap M (by omega)
    refine hmaj.mono' ((hc1.mul hcW).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (W_ap_nonneg M (by omega) v hv))]
    exact hpw v hv
  have hint_le := setIntegral_mono_on hint_lhs hmaj measurableSet_Ioi hpw
  have hmaj_eval : (∫ v in Ioi (0 : ℝ),
      2 * π * (v ^ (((k + 1 : ℕ) : ℝ) + r) * Real.exp (-B * v) +
        ((9 / 4 : ℝ) / B) * (v ^ ((k : ℝ) + r) * Real.exp (-B * v)) +
        (1 / B ^ 2) * (v ^ (((k - 1 : ℕ) : ℝ) + r) * Real.exp (-B * v)))) ≤
      2 * π * (((Nat.factorial (k + 1) : ℝ) * ((k : ℝ) + 2) ^ r +
        (9 / 4 : ℝ) * (Nat.factorial k : ℝ) * ((k : ℝ) + 1) ^ r +
        (Nat.factorial (k - 1) : ℝ) * (k : ℝ) ^ r) / B ^ (x + 2)) := by
    rw [MeasureTheory.integral_const_mul,
      integral_add3_fun hi_p1.1 (hi_0.1.const_mul _) (hi_m1.1.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 := hi_p1.2
    have h2 := mul_le_mul_of_nonneg_left hi_0.2 (show 0 ≤ (9 / 4 : ℝ) / B by positivity)
    have h3 := mul_le_mul_of_nonneg_left hi_m1.2 (show 0 ≤ 1 / B ^ 2 by positivity)
    have he1 : ((k + 1 : ℕ) : ℝ) + r + 1 = x + 2 := by rw [hxk]; push_cast; ring
    have he2 : B * B ^ ((k : ℝ) + r + 1) = B ^ (x + 2) := by
      calc B * B ^ ((k : ℝ) + r + 1) = B ^ (1 : ℝ) * B ^ ((k : ℝ) + r + 1) := by rw [Real.rpow_one]
        _ = B ^ (1 + ((k : ℝ) + r + 1)) := (Real.rpow_add hB _ _).symm
        _ = B ^ (x + 2) := by rw [hxk]; congr 1; ring
    have he3 : B ^ 2 * B ^ (((k - 1 : ℕ) : ℝ) + r + 1) = B ^ (x + 2) := by
      calc B ^ 2 * B ^ (((k - 1 : ℕ) : ℝ) + r + 1) = B ^ ((2 : ℕ) : ℝ) * B ^ (((k - 1 : ℕ) : ℝ) + r + 1) := by rw [Real.rpow_natCast]
        _ = B ^ (((2 : ℕ) : ℝ) + (((k - 1 : ℕ) : ℝ) + r + 1)) := (Real.rpow_add hB _ _).symm
        _ = B ^ (x + 2) := by rw [hxk, Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; congr 1; ring
    have hk1' : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    have hkm1' : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
    rw [he1, hk1'] at h1
    rw [hkm1'] at h3
    have h2' : (9 / 4 : ℝ) / B * ((Nat.factorial k : ℝ) * ((k : ℝ) + 1) ^ r / B ^ ((k : ℝ) + r + 1)) =
        (9 / 4 : ℝ) * (Nat.factorial k : ℝ) * ((k : ℝ) + 1) ^ r / B ^ (x + 2) := by
      rw [← he2]; ring
    have h3' : 1 / B ^ 2 * ((Nat.factorial (k - 1) : ℝ) * (k : ℝ) ^ r / B ^ (((k - 1 : ℕ) : ℝ) + r + 1)) =
        (Nat.factorial (k - 1) : ℝ) * (k : ℝ) ^ r / B ^ (x + 2) := by
      rw [← he3]; ring
    rw [add_div, add_div]
    linarith
  have hscaled : c ^ 3 * ((x / h) * ∫ v in Ioi (0 : ℝ), |(((v : ℂ) * Complex.I) ^ (x : ℂ)).im| * W_ap M v) ≤
      ((Nat.factorial (k + 1) : ℝ) * ((k : ℝ) + 2) ^ r +
        (9 / 4 : ℝ) * (Nat.factorial k : ℝ) * ((k : ℝ) + 1) ^ r +
        (Nat.factorial (k - 1) : ℝ) * (k : ℝ) ^ r) / (x * B ^ (x - 1)) := by
    have hmul := mul_le_mul_of_nonneg_left (hint_le.trans hmaj_eval) (show 0 ≤ c ^ 3 * (x / h) by positivity)
    rw [mul_assoc] at hmul
    refine hmul.trans_eq ?_
    have hB_split : B ^ (x + 2) = B ^ 3 * B ^ (x - 1) := by
      rw [show x + 2 = (3 : ℕ) + (x - 1) by push_cast; ring, Real.rpow_add hB, Real.rpow_natCast]
    rw [hB_split]
    dsimp only [c, h]
    have hpi0 : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have hBx : B ^ (x - 1) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
    field_simp [hx0.ne', hpi0, hB.ne', hBx]
  -- Reduce (k, r, B) to (k', r', B0) using iv_term_mono_nat + iv_term_antitone_r
  refine hscaled.trans ?_
  have hB_factor : ∀ (k' : ℕ) (r' : ℝ), k' ≤ k → (k0 : ℕ) ≤ k' → k' ≤ k0 + 1 →
      0 ≤ r' → r' ≤ r →
      (((Nat.factorial (k + 1) : ℝ) * ((k : ℝ) + 2) ^ r +
        (9 / 4 : ℝ) * (Nat.factorial k : ℝ) * ((k : ℝ) + 1) ^ r +
        (Nat.factorial (k - 1) : ℝ) * (k : ℝ) ^ r) / (x * B ^ (x - 1))) ≤
      (((Nat.factorial (k' + 1) : ℝ) * ((k' : ℝ) + 2) ^ r' +
        (9 / 4 : ℝ) * (Nat.factorial k' : ℝ) * ((k' : ℝ) + 1) ^ r' +
        (Nat.factorial (k' - 1) : ℝ) * (k' : ℝ) ^ r') / (((k' : ℝ) + r') * (8 * (31415 / 10000 : ℝ)) ^ ((k' : ℝ) + r' - 1))) := by
    intro k' r' hkk' hk0k' hk'hi hr'0 hr'le
    have hB_sub : ∀ y : ℝ, B ^ (y - 1) = B ^ y / B := fun y => by
      rw [Real.rpow_sub hB, Real.rpow_one]
    have hstep1 : (((Nat.factorial (k + 1) : ℝ) * ((k : ℝ) + 2) ^ r +
        (9 / 4 : ℝ) * (Nat.factorial k : ℝ) * ((k : ℝ) + 1) ^ r +
        (Nat.factorial (k - 1) : ℝ) * (k : ℝ) ^ r) / (x * B ^ (x - 1))) ≤
        (((Nat.factorial (k' + 1) : ℝ) * ((k' : ℝ) + 2) ^ r' +
        (9 / 4 : ℝ) * (Nat.factorial k' : ℝ) * ((k' : ℝ) + 1) ^ r' +
        (Nat.factorial (k' - 1) : ℝ) * (k' : ℝ) ^ r') / (((k' : ℝ) + r') * B ^ ((k' : ℝ) + r' - 1))) := by
      have hm_1 := (iv_term_mono_nat k' k hkk' 1 (by omega) (by omega) r B hr0 hr1 hB_lo hB_x (by omega)).trans
        (iv_term_antitone_r k' (by omega) (by omega) 1 (by omega) (by omega) r' r B hr'0 hr'le hB_lo)
      have hm_0 := (iv_term_mono_nat k' k hkk' 0 (by omega) (by omega) r B hr0 hr1 hB_lo hB_x (by omega)).trans
        (iv_term_antitone_r k' (by omega) (by omega) 0 (by omega) (by omega) r' r B hr'0 hr'le hB_lo)
      have hm_m1 := (iv_term_mono_nat k' k hkk' (-1) (by omega) (by omega) r B hr0 hr1 hB_lo hB_x (by omega)).trans
        (iv_term_antitone_r k' (by omega) (by omega) (-1) (by omega) (by omega) r' r B hr'0 hr'le hB_lo)
      have hto1 : ∀ n : ℕ, ((n : ℤ) + 1).toNat = n + 1 := fun n => by omega
      have hto0 : ∀ n : ℕ, ((n : ℤ) + 0).toNat = n := fun n => by omega
      have htom1 : ∀ n : ℕ, 1 ≤ n → ((n : ℤ) + -1).toNat = n - 1 := fun n _ => by omega
      simp only [hto1, hto0, htom1 k (by omega), htom1 k' (by omega), Nat.cast_add, Nat.cast_one] at hm_1 hm_0 hm_m1
      have hkm1_eq : ∀ n : ℕ, 1 ≤ n → ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := fun n hn => by
        rw [Nat.cast_sub hn]; push_cast; ring
      rw [hkm1_eq k (by omega), hkm1_eq k' (by omega)] at hm_m1
      rw [hxk, hB_sub ((k : ℝ) + r), hB_sub ((k' : ℝ) + r')]
      have hLHS_eq : ((Nat.factorial (k + 1) : ℝ) * ((k : ℝ) + 2) ^ r +
          (9 / 4 : ℝ) * (Nat.factorial k : ℝ) * ((k : ℝ) + 1) ^ r +
          (Nat.factorial (k - 1) : ℝ) * (k : ℝ) ^ r) / (((k : ℝ) + r) * (B ^ ((k : ℝ) + r) / B)) =
          B * ((Nat.factorial (k + 1) : ℝ) * ((k : ℝ) + 1 + 1) ^ r / (((k : ℝ) + r) * B ^ ((k : ℝ) + r)) +
            (9 / 4 : ℝ) * ((Nat.factorial k : ℝ) * ((k : ℝ) + 1) ^ r / (((k : ℝ) + r) * B ^ ((k : ℝ) + r))) +
            (Nat.factorial (k - 1) : ℝ) * (k : ℝ) ^ r / (((k : ℝ) + r) * B ^ ((k : ℝ) + r))) := by
        have : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
        rw [this]; field_simp [hB.ne']
      have hRHS_eq : ((Nat.factorial (k' + 1) : ℝ) * ((k' : ℝ) + 2) ^ r' +
          (9 / 4 : ℝ) * (Nat.factorial k' : ℝ) * ((k' : ℝ) + 1) ^ r' +
          (Nat.factorial (k' - 1) : ℝ) * (k' : ℝ) ^ r') / (((k' : ℝ) + r') * (B ^ ((k' : ℝ) + r') / B)) =
          B * ((Nat.factorial (k' + 1) : ℝ) * ((k' : ℝ) + 1 + 1) ^ r' / (((k' : ℝ) + r') * B ^ ((k' : ℝ) + r')) +
            (9 / 4 : ℝ) * ((Nat.factorial k' : ℝ) * ((k' : ℝ) + 1) ^ r' / (((k' : ℝ) + r') * B ^ ((k' : ℝ) + r'))) +
            (Nat.factorial (k' - 1) : ℝ) * (k' : ℝ) ^ r' / (((k' : ℝ) + r') * B ^ ((k' : ℝ) + r'))) := by
        have : (k' : ℝ) + 1 + 1 = (k' : ℝ) + 2 := by ring
        rw [this]; field_simp [hB.ne']
      rw [hLHS_eq, hRHS_eq]
      apply mul_le_mul_of_nonneg_left _ hB.le
      linarith
    refine hstep1.trans ?_
    have hB0_le : 8 * (31415 / 10000 : ℝ) ≤ B := by linarith [Real.pi_gt_d4, hB_lo]
    have hexp_nn : 0 ≤ (k' : ℝ) + r' - 1 := by
      have : (4 : ℝ) ≤ k' := by exact_mod_cast (by omega : 4 ≤ k')
      linarith
    have hBp : (8 * (31415 / 10000 : ℝ)) ^ ((k' : ℝ) + r' - 1) ≤ B ^ ((k' : ℝ) + r' - 1) :=
      Real.rpow_le_rpow (by norm_num) hB0_le hexp_nn
    have hk'pos : 0 < (k' : ℝ) + r' := by
      have : (4 : ℝ) ≤ k' := by exact_mod_cast (by omega : 4 ≤ k')
      linarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hBp hk'pos.le)
  by_cases hkk0 : k = k0
  · have hr_ge : r0 ≤ r := by rw [hkk0] at hxk; linarith
    exact (hB_factor k0 r0 (by omega) (le_refl _) (by omega) hr0_0 hr_ge).trans (hC_eq k0 r0 (Or.inl ⟨rfl, rfl⟩))
  · have hk_ge : k0 + 1 ≤ k := by
      have : k0 ≤ k := Nat.le_floor (by linarith)
      omega
    exact (hB_factor (k0 + 1) 0 hk_ge (by omega) (le_refl _) (le_refl 0) hr0).trans (hC_eq (k0 + 1) 0 (Or.inr ⟨rfl, rfl⟩))


lemma exp_pos_le_scaled (a : ℝ) (m : ℕ) (hm : 0 < m) (ha0 : 0 ≤ a) (ha : a ≤ (m : ℝ) / 2) :
    let t := a / (m : ℝ)
    Real.exp a ≤ (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 360) ^ m := by
  dsimp only
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have ht0 : 0 ≤ a / (m : ℝ) := div_nonneg ha0 hm0.le
  have ht1 : a / (m : ℝ) ≤ 1 / 2 := (div_le_iff₀ hm0).mpr (by linarith)
  have hb := (exp_pos_bounds_5 (a / (m : ℝ)) ht0 ht1).2
  have hpow_eq : (Real.exp (a / (m : ℝ))) ^ m = Real.exp a := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp [hm0.ne']
  rw [← hpow_eq]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) hb m

lemma rpow_half_le (a q : ℝ) (ha : 0 ≤ a) (hq : 0 ≤ q) (h : a ≤ q ^ 2) :
    a ^ (1 / 2 : ℝ) ≤ q := by
  have h2 : (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) ≤ q ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast (a ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul ha]
    have he : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
    rw [he, Real.rpow_one]
    exact h
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg ha _) hq (by decide : 2 ≠ 0)).mp h2

lemma le_rpow_half (a q : ℝ) (ha : 0 ≤ a) (hq : 0 ≤ q) (h : q ^ 2 ≤ a) :
    q ≤ a ^ (1 / 2 : ℝ) := by
  have h2 : q ^ (2 : ℕ) ≤ (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast (a ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul ha]
    have he : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
    rw [he, Real.rpow_one]
    exact h
  exact (pow_le_pow_iff_left₀ hq (Real.rpow_nonneg ha _) (by decide : 2 ≠ 0)).mp h2

lemma integrableOn_mul_W_ap (M : ℕ) (hM : 0 < M) (g : ℝ → ℝ)
    (hg_cont : ContinuousOn g (Ioi 0))
    (hdb : ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, 1 ≤ K ∧ ∀ v : ℝ, 0 < v → |g v| ≤ C * (v + v ^ K)) :
    IntegrableOn (fun v : ℝ => g v * W_ap M v) (Ioi 0) volume := by
  have h1 := abel_plana_integrable_term M hM g hg_cont hdb
  have h2 := abel_plana_integrable_term (M + 1) (by omega) g hg_cont hdb
  exact (h1.sub h2).congr_fun (fun v _ => by simp only [Pi.sub_apply]; dsimp only [W_ap]; ring) measurableSet_Ioi

lemma integral_Ioi_shift (f : ℝ → ℝ) (a : ℝ) :
    (∫ u in Ioi a, f u) = ∫ t in Ioi (0 : ℝ), f (a + t) := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_left_eq_self (fun u => (Ioi a).indicator f u) a]
  congr 1; funext t
  by_cases ht : 0 < t
  · have hmem : a + t ∈ Ioi a := by show a < a + t; linarith
    simp [Set.indicator_of_mem hmem, Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
  · have hnmem : a + t ∉ Ioi a := by show ¬ (a < a + t); linarith
    simp [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]

lemma pow_mul_exp_neg_antitone (k : ℕ) (hk : 1 ≤ k) (A c0 c : ℝ) (hA : 0 < A) (hc0 : (k : ℝ) / A ≤ c0) (hc : c0 ≤ c) :
    c ^ k * Real.exp (-A * c) ≤ c0 ^ k * Real.exp (-A * c0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let g : ℝ → ℝ := fun t => t ^ (m + 1) * Real.exp (-A * t)
  have hgd : ∀ t : ℝ, HasDerivAt g (t ^ m * (((m + 1 : ℕ) : ℝ) - A * t) * Real.exp (-A * t)) t := by
    intro t
    have h1 := hasDerivAt_pow (m + 1) t
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-A * s)) (-A * Real.exp (-A * t)) t :=
      ((Real.hasDerivAt_exp (-A * t)).comp t ((hasDerivAt_id t).const_mul (-A))).congr_deriv (by simp; ring)
    refine (h1.mul h2).congr_deriv ?_
    simp [pow_succ]; ring
  have hanti : AntitoneOn g (Set.Ici c0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici c0)
    · exact fun t _ => (hgd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hgd t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : c0 ≤ t := (interior_subset ht : t ∈ Set.Ici c0)
      have ht_nn : 0 ≤ t := le_trans (by positivity) (hc0.trans ht0)
      rw [(hgd t).deriv]
      have hle : ((m + 1 : ℕ) : ℝ) ≤ A * t := by
        have := (div_le_iff₀ hA).mp (hc0.trans ht0)
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht_nn _) (by linarith)) (Real.exp_nonneg _)
  exact hanti (Set.mem_Ici.mpr (le_refl c0)) (Set.mem_Ici.mpr hc) hc

lemma integral_rpow_mul_W_ap_le (M : ℕ) (hM : 4 ≤ M) (k : ℕ) (hk : 4 ≤ k) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (d : ℤ) (hd1 : -1 ≤ d) (hd2 : d ≤ 1) :
    let B : ℝ := 2 * π * (M : ℝ)
    let m1 := ((k : ℤ) + (d + 1)).toNat
    let m0 := ((k : ℤ) + d).toNat
    let mm1 := ((k : ℤ) + (d - 1)).toNat
    IntegrableOn (fun v : ℝ => v ^ ((k : ℝ) + r + (d : ℝ)) * W_ap M v) (Ioi 0) volume ∧
    (∫ v in Ioi (0 : ℝ), v ^ ((k : ℝ) + r + (d : ℝ)) * W_ap M v) ≤
      2 * π * (((Nat.factorial m1 : ℝ) * ((m1 : ℝ) + 1) ^ r +
        (9 / 4 : ℝ) * (Nat.factorial m0 : ℝ) * ((m0 : ℝ) + 1) ^ r +
        (Nat.factorial mm1 : ℝ) * ((mm1 : ℝ) + 1) ^ r) / B ^ ((k : ℝ) + r + (d : ℝ) + 2)) := by
  dsimp only
  let B : ℝ := 2 * π * (M : ℝ)
  have hB : 0 < B := by dsimp only [B]; positivity
  let m1 := ((k : ℤ) + (d + 1)).toNat
  let m0 := ((k : ℤ) + d).toNat
  let mm1 := ((k : ℤ) + (d - 1)).toNat
  have hm1_eq : (m1 : ℝ) = (k : ℝ) + (d : ℝ) + 1 := by
    dsimp only [m1]
    have h1 : (0 : ℤ) ≤ (k : ℤ) + (d + 1) := by omega
    have h2 : (((k : ℤ) + (d + 1)).toNat : ℤ) = (k : ℤ) + (d + 1) := Int.toNat_of_nonneg h1
    exact_mod_cast (show (((k : ℤ) + (d + 1)).toNat : ℤ) = (k : ℤ) + d + 1 by omega)
  have hm0_eq : (m0 : ℝ) = (k : ℝ) + (d : ℝ) := by
    dsimp only [m0]
    have h1 : (0 : ℤ) ≤ (k : ℤ) + d := by omega
    exact_mod_cast (Int.toNat_of_nonneg h1)
  have hmm1_eq : (mm1 : ℝ) = (k : ℝ) + (d : ℝ) - 1 := by
    dsimp only [mm1]
    have h1 : (0 : ℤ) ≤ (k : ℤ) + (d - 1) := by omega
    exact_mod_cast (show (((k : ℤ) + (d - 1)).toNat : ℤ) = (k : ℤ) + d - 1 by omega)
  have hi1 := integral_rpow_exp_neg_le m1 r B hr0 hr1 hB
  have hi0 := integral_rpow_exp_neg_le m0 r B hr0 hr1 hB
  have him1 := integral_rpow_exp_neg_le mm1 r B hr0 hr1 hB
  have hmaj : IntegrableOn (fun v : ℝ =>
      2 * π * (v ^ ((m1 : ℝ) + r) * Real.exp (-B * v) +
        ((9 / 4 : ℝ) / B) * (v ^ ((m0 : ℝ) + r) * Real.exp (-B * v)) +
        (1 / B ^ 2) * (v ^ ((mm1 : ℝ) + r) * Real.exp (-B * v)))) (Ioi 0) volume :=
    ((hi1.1.add (hi0.1.const_mul _)).add (him1.1.const_mul _)).const_mul (2 * π)
  have hpw : ∀ v ∈ Ioi (0 : ℝ),
      v ^ ((k : ℝ) + r + (d : ℝ)) * W_ap M v ≤
      2 * π * (v ^ ((m1 : ℝ) + r) * Real.exp (-B * v) +
        ((9 / 4 : ℝ) / B) * (v ^ ((m0 : ℝ) + r) * Real.exp (-B * v)) +
        (1 / B ^ 2) * (v ^ ((mm1 : ℝ) + r) * Real.exp (-B * v))) := by
    intro v hv
    have hv0 : 0 < v := hv
    have hW := W_ap_upper_iv M hM v hv0
    have h1 := mul_le_mul_of_nonneg_left hW (Real.rpow_nonneg hv0.le ((k : ℝ) + r + (d : ℝ)))
    refine h1.trans_eq ?_
    have hp1 : v ^ ((k : ℝ) + r + (d : ℝ)) * v = v ^ ((m1 : ℝ) + r) := by
      rw [hm1_eq, show (k : ℝ) + (d : ℝ) + 1 + r = ((k : ℝ) + r + (d : ℝ)) + 1 by ring]
      conv_rhs => rw [Real.rpow_add hv0, Real.rpow_one]
    have hp0 : v ^ ((k : ℝ) + r + (d : ℝ)) = v ^ ((m0 : ℝ) + r) := by
      rw [hm0_eq]; congr 1; ring
    have hpm1 : v ^ ((k : ℝ) + r + (d : ℝ)) * (1 / (B ^ 2 * v)) = (1 / B ^ 2) * v ^ ((mm1 : ℝ) + r) := by
      rw [hmm1_eq, show (k : ℝ) + (d : ℝ) - 1 + r = ((k : ℝ) + r + (d : ℝ)) - 1 by ring]
      conv_rhs => rw [Real.rpow_sub hv0, Real.rpow_one]
      field_simp [hB.ne', hv0.ne']
    have h2pi : -2 * π * (M : ℝ) * v = -B * v := by dsimp only [B]; ring
    rw [h2pi]
    have hmul : v ^ ((k : ℝ) + r + (d : ℝ)) * (2 * π * Real.exp (-B * v) *
        (v + (9 / 4 : ℝ) / B + 1 / (B ^ 2 * v))) =
        2 * π * (v ^ ((k : ℝ) + r + (d : ℝ)) * v * Real.exp (-B * v) +
          (9 / 4 : ℝ) / B * (v ^ ((k : ℝ) + r + (d : ℝ)) * Real.exp (-B * v)) +
          v ^ ((k : ℝ) + r + (d : ℝ)) * (1 / (B ^ 2 * v)) * Real.exp (-B * v)) := by ring
    dsimp only [B] at hmul hpm1 ⊢
    rw [hmul, hp1, hpm1, ← hp0]
    ring
  have hint_lhs : IntegrableOn (fun v : ℝ => v ^ ((k : ℝ) + r + (d : ℝ)) * W_ap M v) (Ioi 0) volume := by
    have hc1 : ContinuousOn (fun v : ℝ => v ^ ((k : ℝ) + r + (d : ℝ))) (Ioi 0) :=
      (Real.continuous_rpow_const (by
        have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
        have hd1' : (-1 : ℝ) ≤ d := by exact_mod_cast hd1
        linarith)).continuousOn
    have hcW : ContinuousOn (W_ap M) (Ioi 0) := continuousOn_W_ap M (by omega)
    refine hmaj.mono' ((hc1.mul hcW).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hv) _) (W_ap_nonneg M (by omega) v hv))]
    exact hpw v hv
  refine ⟨hint_lhs, ?_⟩
  have hle := setIntegral_mono_on hint_lhs hmaj measurableSet_Ioi hpw
  refine hle.trans ?_
  rw [MeasureTheory.integral_const_mul,
    integral_add3_fun hi1.1 (hi0.1.const_mul _) (him1.1.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 := hi1.2
  have h2 := mul_le_mul_of_nonneg_left hi0.2 (show 0 ≤ (9 / 4 : ℝ) / B by positivity)
  have h3 := mul_le_mul_of_nonneg_left him1.2 (show 0 ≤ 1 / B ^ 2 by positivity)
  have he1 : (m1 : ℝ) + r + 1 = (k : ℝ) + r + (d : ℝ) + 2 := by rw [hm1_eq]; ring
  have he2 : B * B ^ ((m0 : ℝ) + r + 1) = B ^ ((k : ℝ) + r + (d : ℝ) + 2) := by
    calc B * B ^ ((m0 : ℝ) + r + 1) = B ^ (1 : ℝ) * B ^ ((m0 : ℝ) + r + 1) := by rw [Real.rpow_one]
      _ = B ^ (1 + ((m0 : ℝ) + r + 1)) := (Real.rpow_add hB _ _).symm
      _ = B ^ ((k : ℝ) + r + (d : ℝ) + 2) := by rw [hm0_eq]; congr 1; ring
  have he3 : B ^ 2 * B ^ ((mm1 : ℝ) + r + 1) = B ^ ((k : ℝ) + r + (d : ℝ) + 2) := by
    calc B ^ 2 * B ^ ((mm1 : ℝ) + r + 1) = B ^ ((2 : ℕ) : ℝ) * B ^ ((mm1 : ℝ) + r + 1) := by rw [Real.rpow_natCast]
      _ = B ^ (((2 : ℕ) : ℝ) + ((mm1 : ℝ) + r + 1)) := (Real.rpow_add hB _ _).symm
      _ = B ^ ((k : ℝ) + r + (d : ℝ) + 2) := by rw [hmm1_eq]; push_cast; congr 1; ring
  rw [he1] at h1
  have h2' : (9 / 4 : ℝ) / B * ((Nat.factorial m0 : ℝ) * ((m0 : ℝ) + 1) ^ r / B ^ ((m0 : ℝ) + r + 1)) =
      (9 / 4 : ℝ) * (Nat.factorial m0 : ℝ) * ((m0 : ℝ) + 1) ^ r / B ^ ((k : ℝ) + r + (d : ℝ) + 2) := by
    rw [← he2]; ring
  have h3' : 1 / B ^ 2 * ((Nat.factorial mm1 : ℝ) * ((mm1 : ℝ) + 1) ^ r / B ^ ((mm1 : ℝ) + r + 1)) =
      (Nat.factorial mm1 : ℝ) * ((mm1 : ℝ) + 1) ^ r / B ^ ((k : ℝ) + r + (d : ℝ) + 2) := by
    rw [← he3]; ring
  rw [add_div, add_div]
  linarith

/-- Master `c^5 * iv2` bound for all `M >= 4`, `x >= k0 + r0`, `x <= 4*M`. -/
lemma iv2_c5_bound (M : ℕ) (hM : 4 ≤ M) (x : ℝ) (hx45 : 9 / 2 ≤ x) (hxM : x ≤ 4 * (M : ℝ))
    (k0 : ℕ) (hk0_lo : 4 ≤ k0) (hk0_hi : k0 ≤ 8) (r0 : ℝ) (hr0_0 : 0 ≤ r0) (_hr0_1 : r0 ≤ 1)
    (hx_lo : (k0 : ℝ) + r0 ≤ x) (C_iv2 : ℝ)
    (hC_eq : ∀ (k' : ℕ) (r' : ℝ), (k' = k0 ∧ r' = r0) ∨ (k' = k0 + 1 ∧ r' = 0) →
      let B0 : ℝ := 8 * (31415 / 10000 : ℝ)
      let term := fun (d : ℤ) (s : ℤ) =>
        let m := ((k' : ℤ) + s).toNat
        (Nat.factorial m : ℝ) * ((m : ℝ) + 1) ^ r' /
          (((k' : ℝ) + r') * B0 ^ ((k' : ℝ) + r' + (d : ℝ) - 3))
      (11 / 20 : ℝ) * (term (-1) 0 + (9 / 4 : ℝ) * term (-1) (-1) + term (-1) (-2)) +
      (5 / 2 : ℝ) * (term 0 1 + (9 / 4 : ℝ) * term 0 0 + term 0 (-1)) +
      (11 / 20 : ℝ) * (term 1 2 + (9 / 4 : ℝ) * term 1 1 + term 1 0) ≤ C_iv2) :
    let B : ℝ := 2 * π * (M : ℝ)
    let c : ℝ := B / x
    let h : ℝ := 2 * π / x
    c ^ 5 * ((x ^ 3 / h) * ∫ v in Ioi (0 : ℝ),
      |(((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im| * W_ap M v) ≤ C_iv2 := by
  dsimp only
  let B : ℝ := 2 * π * (M : ℝ)
  let c : ℝ := B / x
  let h : ℝ := 2 * π / x
  have hB : 0 < B := by dsimp only [B]; positivity
  have hx0 : 0 < x := by linarith
  have hB_lo : 8 * π ≤ B := by
    have : (4 : ℝ) ≤ M := by exact_mod_cast hM
    dsimp only [B]; nlinarith [Real.pi_pos]
  let k : ℕ := Nat.floor x
  let r : ℝ := x - (k : ℝ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le hx0.le)
  have hr1 : r ≤ 1 := by
    have : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    dsimp only [r]; linarith
  have hxk : x = (k : ℝ) + r := by dsimp only [r]; ring
  have hk4 : 4 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hB_x : (π / 2) * ((k : ℝ) + r) ≤ B := by rw [← hxk]; dsimp only [B]; nlinarith [Real.pi_pos, hxM]
  have hdm1 := integral_rpow_mul_W_ap_le M hM k hk4 r hr0 hr1 (-1) (by omega) (by omega)
  have hd0 := integral_rpow_mul_W_ap_le M hM k hk4 r hr0 hr1 0 (by omega) (by omega)
  have hd1 := integral_rpow_mul_W_ap_le M hM k hk4 r hr0 hr1 1 (by omega) (by omega)
  have hmaj : IntegrableOn (fun v : ℝ =>
      (11 / 20 : ℝ) * (v ^ ((k : ℝ) + r + ((-1 : ℤ) : ℝ)) * W_ap M v) +
      (5 / 2 : ℝ) * (v ^ ((k : ℝ) + r + ((0 : ℤ) : ℝ)) * W_ap M v) +
      (11 / 20 : ℝ) * (v ^ ((k : ℝ) + r + ((1 : ℤ) : ℝ)) * W_ap M v)) (Ioi 0) volume :=
    ((hdm1.1.const_mul _).add (hd0.1.const_mul _)).add (hd1.1.const_mul _)
  have hpw : ∀ v ∈ Ioi (0 : ℝ),
      |(((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im| * W_ap M v ≤
      (11 / 20 : ℝ) * (v ^ ((k : ℝ) + r + ((-1 : ℤ) : ℝ)) * W_ap M v) +
      (5 / 2 : ℝ) * (v ^ ((k : ℝ) + r + ((0 : ℤ) : ℝ)) * W_ap M v) +
      (11 / 20 : ℝ) * (v ^ ((k : ℝ) + r + ((1 : ℤ) : ℝ)) * W_ap M v) := by
    intro v hv
    have hv0 : 0 < v := hv
    have him : |(((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im| ≤
        v ^ x * (Real.log v ^ 2 + (π / 2) ^ 2) :=
      (Complex.abs_im_le_norm _).trans_eq (norm_fc2_mul_I x v hv0)
    have hlog := log_sq_le_inv_add v hv0
    have hpi2 : (π / 2) ^ 2 ≤ 5 / 2 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
    have hW0 : 0 ≤ W_ap M v := W_ap_nonneg M (by omega) v hv0
    have hpt : v ^ x * (Real.log v ^ 2 + (π / 2) ^ 2) ≤
        (11 / 20 : ℝ) * v ^ ((k : ℝ) + r + ((-1 : ℤ) : ℝ)) +
        (5 / 2 : ℝ) * v ^ ((k : ℝ) + r + ((0 : ℤ) : ℝ)) +
        (11 / 20 : ℝ) * v ^ ((k : ℝ) + r + ((1 : ℤ) : ℝ)) := by
      have ha : v ^ x * v⁻¹ = v ^ ((k : ℝ) + r + ((-1 : ℤ) : ℝ)) := by
        rw [hxk, Int.cast_neg, Int.cast_one, ← sub_eq_add_neg]
        conv_rhs => rw [Real.rpow_sub hv0, Real.rpow_one]
        rw [div_eq_mul_inv]
      have hb : v ^ x = v ^ ((k : ℝ) + r + ((0 : ℤ) : ℝ)) := by rw [hxk]; simp
      have hc : v ^ x * v = v ^ ((k : ℝ) + r + ((1 : ℤ) : ℝ)) := by
        rw [hxk, Int.cast_one]
        conv_rhs => rw [Real.rpow_add hv0, Real.rpow_one]
      have h1 := mul_le_mul_of_nonneg_left (show Real.log v ^ 2 + (π / 2) ^ 2 ≤ (11 / 20) * (v⁻¹ + v) + 5 / 2 by linarith)
        (Real.rpow_nonneg hv0.le x)
      rw [← ha, ← hb, ← hc]; linarith [h1]
    exact (mul_le_mul_of_nonneg_right (him.trans hpt) hW0).trans_eq (by ring)
  have hint_lhs : IntegrableOn (fun v : ℝ =>
      |(((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im| * W_ap M v) (Ioi 0) volume := by
    have hc1 : ContinuousOn (fun v : ℝ =>
        |(((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im|) (Ioi 0) :=
      continuous_abs.comp_continuousOn (continuousOn_im_fc2_mul_I x)
    have hcW : ContinuousOn (W_ap M) (Ioi 0) := continuousOn_W_ap M (by omega)
    refine hmaj.mono' ((hc1.mul hcW).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (W_ap_nonneg M (by omega) v hv))]
    exact hpw v hv
  have hint_le := setIntegral_mono_on hint_lhs hmaj measurableSet_Ioi hpw
  rw [integral_add3_fun (hdm1.1.const_mul _) (hd0.1.const_mul _) (hd1.1.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hint_le
  -- Reduce each (d, s) term from (k, r, B) to (k', r', B0)
  have hterm_red : ∀ (k' : ℕ) (r' : ℝ) (d s : ℤ),
      k' ≤ k → k0 ≤ k' → k' ≤ k0 + 1 → 0 ≤ r' → r' ≤ r →
      -1 ≤ d → d ≤ 1 → d - 1 ≤ s → s ≤ d + 1 →
      let m := ((k : ℤ) + s).toNat
      let m' := ((k' : ℤ) + s).toNat
      let B0 : ℝ := 8 * (31415 / 10000 : ℝ)
      c ^ 5 * ((x ^ 3 / h) * (2 * π * ((Nat.factorial m : ℝ) * ((m : ℝ) + 1) ^ r / B ^ ((k : ℝ) + r + (d : ℝ) + 2)))) ≤
      (Nat.factorial m' : ℝ) * ((m' : ℝ) + 1) ^ r' / (((k' : ℝ) + r') * B0 ^ ((k' : ℝ) + r' + (d : ℝ) - 3)) := by
    intro k' r' d s hkk' hk0k' hk'hi hr'0 hr'le hd1 hd2 hs1 hs2
    dsimp only
    let m := ((k : ℤ) + s).toNat
    let m' := ((k' : ℤ) + s).toNat
    have hscale : c ^ 5 * ((x ^ 3 / h) * (2 * π * ((Nat.factorial m : ℝ) * ((m : ℝ) + 1) ^ r / B ^ ((k : ℝ) + r + (d : ℝ) + 2)))) =
        B ^ ((3 : ℝ) - (d : ℝ)) *
          ((Nat.factorial m : ℝ) * ((m : ℝ) + 1) ^ r / (((k : ℝ) + r) * B ^ ((k : ℝ) + r))) := by
      have hB_sp : B ^ ((k : ℝ) + r + (d : ℝ) + 2) = B ^ ((k : ℝ) + r) * B ^ ((d : ℝ) + 2) := by
        rw [show (k : ℝ) + r + (d : ℝ) + 2 = ((k : ℝ) + r) + ((d : ℝ) + 2) by ring, Real.rpow_add hB]
      have hB_5 : B ^ (5 : ℕ) = B ^ ((3 : ℝ) - (d : ℝ)) * B ^ ((d : ℝ) + 2) := by
        rw [← Real.rpow_add hB, show (3 : ℝ) - (d : ℝ) + ((d : ℝ) + 2) = (5 : ℕ) by push_cast; ring, Real.rpow_natCast]
      rw [hB_sp, ← hxk]
      dsimp only [c, h]
      rw [div_pow, hB_5]
      have hpi0 : (π : ℝ) ≠ 0 := Real.pi_ne_zero
      have hBx : B ^ x ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
      have hBd2 : B ^ ((d : ℝ) + 2) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
      field_simp [hx0.ne', hpi0, hBx, hBd2]
    rw [hscale]
    have hm_red := (iv_term_mono_nat k' k hkk' s (by omega) (by omega) r B hr0 hr1 hB_lo hB_x (by omega)).trans
      (iv_term_antitone_r k' (by omega) (by omega) s (by omega) (by omega) r' r B hr'0 hr'le hB_lo)
    have hstep1 := mul_le_mul_of_nonneg_left hm_red (Real.rpow_nonneg hB.le ((3 : ℝ) - (d : ℝ)))
    have hrew2 : B ^ ((3 : ℝ) - (d : ℝ)) *
          ((Nat.factorial m' : ℝ) * ((m' : ℝ) + 1) ^ r' / (((k' : ℝ) + r') * B ^ ((k' : ℝ) + r'))) =
        (Nat.factorial m' : ℝ) * ((m' : ℝ) + 1) ^ r' / (((k' : ℝ) + r') * B ^ ((k' : ℝ) + r' + (d : ℝ) - 3)) := by
      have hB_eq : B ^ ((k' : ℝ) + r') = B ^ ((3 : ℝ) - (d : ℝ)) * B ^ ((k' : ℝ) + r' + (d : ℝ) - 3) := by
        rw [← Real.rpow_add hB]; congr 1; ring
      rw [hB_eq]
      have hB3d : B ^ ((3 : ℝ) - (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
      have hBk' : B ^ ((k' : ℝ) + r' + (d : ℝ) - 3) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
      have hk'pos : (k' : ℝ) + r' ≠ 0 := by
        have : (4 : ℝ) ≤ k' := by exact_mod_cast (by omega : 4 ≤ k')
        linarith
      field_simp [hB3d, hBk', hk'pos]
    rw [hrew2] at hstep1
    refine hstep1.trans ?_
    have hB0_le : 8 * (31415 / 10000 : ℝ) ≤ B := by linarith [Real.pi_gt_d4, hB_lo]
    have hexp_nn : 0 ≤ (k' : ℝ) + r' + (d : ℝ) - 3 := by
      have : (4 : ℝ) ≤ k' := by exact_mod_cast (by omega : 4 ≤ k')
      have : (-1 : ℝ) ≤ d := by exact_mod_cast hd1
      linarith
    have hBp : (8 * (31415 / 10000 : ℝ)) ^ ((k' : ℝ) + r' + (d : ℝ) - 3) ≤ B ^ ((k' : ℝ) + r' + (d : ℝ) - 3) :=
      Real.rpow_le_rpow (by norm_num) hB0_le hexp_nn
    have hk'pos : 0 < (k' : ℝ) + r' := by
      have : (4 : ℝ) ≤ k' := by exact_mod_cast (by omega : 4 ≤ k')
      linarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hBp hk'pos.le)
  have hcombine : ∀ (k' : ℕ) (r' : ℝ), k' ≤ k → k0 ≤ k' → k' ≤ k0 + 1 → 0 ≤ r' → r' ≤ r →
      c ^ 5 * ((x ^ 3 / h) * ∫ v in Ioi (0 : ℝ),
        |(((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im| * W_ap M v) ≤
      (let B0 : ℝ := 8 * (31415 / 10000 : ℝ)
       let term := fun (d : ℤ) (s : ℤ) =>
         let m := ((k' : ℤ) + s).toNat
         (Nat.factorial m : ℝ) * ((m : ℝ) + 1) ^ r' /
           (((k' : ℝ) + r') * B0 ^ ((k' : ℝ) + r' + (d : ℝ) - 3))
       (11 / 20 : ℝ) * (term (-1) 0 + (9 / 4 : ℝ) * term (-1) (-1) + term (-1) (-2)) +
       (5 / 2 : ℝ) * (term 0 1 + (9 / 4 : ℝ) * term 0 0 + term 0 (-1)) +
       (11 / 20 : ℝ) * (term 1 2 + (9 / 4 : ℝ) * term 1 1 + term 1 0)) := by
    intro k' r' hkk' hk0k' hk'hi hr'0 hr'le
    dsimp only
    have hmul := mul_le_mul_of_nonneg_left
      (hint_le.trans (by
        have a1 := mul_le_mul_of_nonneg_left hdm1.2 (by norm_num : (0 : ℝ) ≤ 11 / 20)
        have a2 := mul_le_mul_of_nonneg_left hd0.2 (by norm_num : (0 : ℝ) ≤ 5 / 2)
        have a3 := mul_le_mul_of_nonneg_left hd1.2 (by norm_num : (0 : ℝ) ≤ 11 / 20)
        exact add_le_add (add_le_add a1 a2) a3))
      (show 0 ≤ c ^ 5 * (x ^ 3 / h) by positivity)
    have h1 := hterm_red k' r' (-1) 0 hkk' hk0k' hk'hi hr'0 hr'le (by omega) (by omega) (by omega) (by omega)
    have h2 := hterm_red k' r' (-1) (-1) hkk' hk0k' hk'hi hr'0 hr'le (by omega) (by omega) (by omega) (by omega)
    have h3 := hterm_red k' r' (-1) (-2) hkk' hk0k' hk'hi hr'0 hr'le (by omega) (by omega) (by omega) (by omega)
    have h4 := hterm_red k' r' 0 1 hkk' hk0k' hk'hi hr'0 hr'le (by omega) (by omega) (by omega) (by omega)
    have h5 := hterm_red k' r' 0 0 hkk' hk0k' hk'hi hr'0 hr'le (by omega) (by omega) (by omega) (by omega)
    have h6 := hterm_red k' r' 0 (-1) hkk' hk0k' hk'hi hr'0 hr'le (by omega) (by omega) (by omega) (by omega)
    have h7 := hterm_red k' r' 1 2 hkk' hk0k' hk'hi hr'0 hr'le (by omega) (by omega) (by omega) (by omega)
    have h8 := hterm_red k' r' 1 1 hkk' hk0k' hk'hi hr'0 hr'le (by omega) (by omega) (by omega) (by omega)
    have h9 := hterm_red k' r' 1 0 hkk' hk0k' hk'hi hr'0 hr'le (by omega) (by omega) (by omega) (by omega)
    have hsplit : ∀ (a1 a2 a3 Bq : ℝ),
        c ^ 5 * ((x ^ 3 / h) * (2 * π * ((a1 + (9 / 4 : ℝ) * a2 + a3) / Bq))) =
        c ^ 5 * ((x ^ 3 / h) * (2 * π * (a1 / Bq))) +
        (9 / 4 : ℝ) * (c ^ 5 * ((x ^ 3 / h) * (2 * π * (a2 / Bq)))) +
        c ^ 5 * ((x ^ 3 / h) * (2 * π * (a3 / Bq))) := fun _ _ _ _ => by ring
    have heq_m1 : (-1 : ℤ) + 1 = 0 := rfl
    have heq_m2 : (-1 : ℤ) - 1 = -2 := rfl
    have heq_01 : (0 : ℤ) + 1 = 1 := rfl
    have heq_0m : (0 : ℤ) - 1 = -1 := rfl
    have heq_11 : (1 : ℤ) + 1 = 2 := rfl
    have heq_1m : (1 : ℤ) - 1 = 0 := rfl
    simp only [heq_m1, heq_m2, heq_01, heq_0m, heq_11, heq_1m] at hmul
    have hlin : c ^ 5 * ((x ^ 3 / h) * (
        (11 / 20 : ℝ) * (2 * π * (((Nat.factorial ((k : ℤ) + 0).toNat : ℝ) * ((((k : ℤ) + 0).toNat : ℝ) + 1) ^ r +
            (9 / 4 : ℝ) * (Nat.factorial ((k : ℤ) + -1).toNat : ℝ) * ((((k : ℤ) + -1).toNat : ℝ) + 1) ^ r +
            (Nat.factorial ((k : ℤ) + -2).toNat : ℝ) * ((((k : ℤ) + -2).toNat : ℝ) + 1) ^ r) / B ^ ((k : ℝ) + r + ((-1 : ℤ) : ℝ) + 2))) +
        (5 / 2 : ℝ) * (2 * π * (((Nat.factorial ((k : ℤ) + 1).toNat : ℝ) * ((((k : ℤ) + 1).toNat : ℝ) + 1) ^ r +
            (9 / 4 : ℝ) * (Nat.factorial ((k : ℤ) + 0).toNat : ℝ) * ((((k : ℤ) + 0).toNat : ℝ) + 1) ^ r +
            (Nat.factorial ((k : ℤ) + -1).toNat : ℝ) * ((((k : ℤ) + -1).toNat : ℝ) + 1) ^ r) / B ^ ((k : ℝ) + r + ((0 : ℤ) : ℝ) + 2))) +
        (11 / 20 : ℝ) * (2 * π * (((Nat.factorial ((k : ℤ) + 2).toNat : ℝ) * ((((k : ℤ) + 2).toNat : ℝ) + 1) ^ r +
            (9 / 4 : ℝ) * (Nat.factorial ((k : ℤ) + 1).toNat : ℝ) * ((((k : ℤ) + 1).toNat : ℝ) + 1) ^ r +
            (Nat.factorial ((k : ℤ) + 0).toNat : ℝ) * ((((k : ℤ) + 0).toNat : ℝ) + 1) ^ r) / B ^ ((k : ℝ) + r + ((1 : ℤ) : ℝ) + 2))))) =
        (11 / 20 : ℝ) * (c ^ 5 * ((x ^ 3 / h) * (2 * π * ((Nat.factorial ((k : ℤ) + 0).toNat : ℝ) * ((((k : ℤ) + 0).toNat : ℝ) + 1) ^ r / B ^ ((k : ℝ) + r + ((-1 : ℤ) : ℝ) + 2)))) +
          (9 / 4 : ℝ) * (c ^ 5 * ((x ^ 3 / h) * (2 * π * ((Nat.factorial ((k : ℤ) + -1).toNat : ℝ) * ((((k : ℤ) + -1).toNat : ℝ) + 1) ^ r / B ^ ((k : ℝ) + r + ((-1 : ℤ) : ℝ) + 2))))) +
          c ^ 5 * ((x ^ 3 / h) * (2 * π * ((Nat.factorial ((k : ℤ) + -2).toNat : ℝ) * ((((k : ℤ) + -2).toNat : ℝ) + 1) ^ r / B ^ ((k : ℝ) + r + ((-1 : ℤ) : ℝ) + 2))))) +
        (5 / 2 : ℝ) * (c ^ 5 * ((x ^ 3 / h) * (2 * π * ((Nat.factorial ((k : ℤ) + 1).toNat : ℝ) * ((((k : ℤ) + 1).toNat : ℝ) + 1) ^ r / B ^ ((k : ℝ) + r + ((0 : ℤ) : ℝ) + 2)))) +
          (9 / 4 : ℝ) * (c ^ 5 * ((x ^ 3 / h) * (2 * π * ((Nat.factorial ((k : ℤ) + 0).toNat : ℝ) * ((((k : ℤ) + 0).toNat : ℝ) + 1) ^ r / B ^ ((k : ℝ) + r + ((0 : ℤ) : ℝ) + 2))))) +
          c ^ 5 * ((x ^ 3 / h) * (2 * π * ((Nat.factorial ((k : ℤ) + -1).toNat : ℝ) * ((((k : ℤ) + -1).toNat : ℝ) + 1) ^ r / B ^ ((k : ℝ) + r + ((0 : ℤ) : ℝ) + 2))))) +
        (11 / 20 : ℝ) * (c ^ 5 * ((x ^ 3 / h) * (2 * π * ((Nat.factorial ((k : ℤ) + 2).toNat : ℝ) * ((((k : ℤ) + 2).toNat : ℝ) + 1) ^ r / B ^ ((k : ℝ) + r + ((1 : ℤ) : ℝ) + 2)))) +
          (9 / 4 : ℝ) * (c ^ 5 * ((x ^ 3 / h) * (2 * π * ((Nat.factorial ((k : ℤ) + 1).toNat : ℝ) * ((((k : ℤ) + 1).toNat : ℝ) + 1) ^ r / B ^ ((k : ℝ) + r + ((1 : ℤ) : ℝ) + 2))))) +
          c ^ 5 * ((x ^ 3 / h) * (2 * π * ((Nat.factorial ((k : ℤ) + 0).toNat : ℝ) * ((((k : ℤ) + 0).toNat : ℝ) + 1) ^ r / B ^ ((k : ℝ) + r + ((1 : ℤ) : ℝ) + 2))))) := by
      ring
    linarith [hmul, hlin, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  by_cases hkk0 : k = k0
  · have hr_ge : r0 ≤ r := by rw [hkk0] at hxk; linarith
    exact (hcombine k0 r0 (by omega) (le_refl _) (by omega) hr0_0 hr_ge).trans (hC_eq k0 r0 (Or.inl ⟨rfl, rfl⟩))
  · have hk_ge : k0 + 1 ≤ k := by
      have : k0 ≤ k := Nat.le_floor (by linarith)
      omega
    exact (hcombine (k0 + 1) 0 hk_ge (by omega) (le_refl _) (le_refl 0) hr0).trans (hC_eq (k0 + 1) 0 (Or.inr ⟨rfl, rfl⟩))

lemma iv0_c3_x8 (M : ℕ) (hM : 4 ≤ M) (x : ℝ) (hx8 : 8 ≤ x) (hxM : x ≤ 4 * (M : ℝ)) :
    let B : ℝ := 2 * π * (M : ℝ)
    let c : ℝ := B / x
    let h : ℝ := 2 * π / x
    c ^ 3 * ((x / h) * ∫ v in Ioi (0 : ℝ),
      |(((v : ℂ) * Complex.I) ^ (x : ℂ)).im| * W_ap M v) ≤ 1 / 1000 := by
  refine iv0_c3_bound M hM x (by linarith) hxM 8 (by omega) (by omega) 0 (by norm_num) (by norm_num) (by push_cast; linarith) (1 / 1000) ?_
  rintro k' r' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · simp only [Nat.cast_ofNat, Real.rpow_zero, mul_one, add_zero]
    rw [show (8 : ℝ) - 1 = (7 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num [Nat.factorial]
  · simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Real.rpow_zero, mul_one, add_zero]
    rw [show (8 : ℝ) + 1 - 1 = (8 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num [Nat.factorial]

lemma iv0_c3_x45 (M : ℕ) (hM : 4 ≤ M) (x : ℝ) (hx45 : 9 / 2 ≤ x) (hxM : x ≤ 4 * (M : ℝ)) :
    let B : ℝ := 2 * π * (M : ℝ)
    let c : ℝ := B / x
    let h : ℝ := 2 * π / x
    c ^ 3 * ((x / h) * ∫ v in Ioi (0 : ℝ),
      |(((v : ℂ) * Complex.I) ^ (x : ℂ)).im| * W_ap M v) ≤ 1 / 500 := by
  refine iv0_c3_bound M hM x hx45 hxM 4 (by omega) (by omega) (1 / 2) (by norm_num) (by norm_num) (by push_cast; linarith) (1 / 500) ?_
  rintro k' r' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · dsimp only
    simp only [Nat.cast_ofNat]
    have h6 : ((4 : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ 245 / 100 := rpow_half_le _ _ (by norm_num) (by norm_num) (by norm_num)
    have h5 : ((4 : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ 224 / 100 := rpow_half_le _ _ (by norm_num) (by norm_num) (by norm_num)
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := rpow_half_le _ _ (by norm_num) (by norm_num) (by norm_num)
    have hB : (5 : ℝ) ≤ (8 * (31415 / 10000 : ℝ)) ^ (1 / 2 : ℝ) := le_rpow_half _ _ (by norm_num) (by norm_num) (by norm_num)
    have hBp : (8 * (31415 / 10000 : ℝ)) ^ ((4 : ℝ) + 1 / 2 - 1) =
        (8 * (31415 / 10000 : ℝ)) ^ (3 : ℕ) * (8 * (31415 / 10000 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) + 1 / 2 - 1 = (3 : ℕ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num), Real.rpow_natCast]
    rw [hBp]
    have hden : ((4 : ℝ) + 1 / 2) * ((8 * (31415 / 10000 : ℝ)) ^ (3 : ℕ) * 5) ≤
        ((4 : ℝ) + 1 / 2) * ((8 * (31415 / 10000 : ℝ)) ^ (3 : ℕ) * (8 * (31415 / 10000 : ℝ)) ^ (1 / 2 : ℝ)) := by gcongr
    have hnum : (Nat.factorial (4 + 1) : ℝ) * ((4 : ℝ) + 2) ^ (1 / 2 : ℝ) +
        (9 / 4 : ℝ) * (Nat.factorial 4 : ℝ) * ((4 : ℝ) + 1) ^ (1 / 2 : ℝ) +
        (Nat.factorial (4 - 1) : ℝ) * (4 : ℝ) ^ (1 / 2 : ℝ) ≤
        (Nat.factorial (4 + 1) : ℝ) * (245 / 100) +
        (9 / 4 : ℝ) * (Nat.factorial 4 : ℝ) * (224 / 100) +
        (Nat.factorial (4 - 1) : ℝ) * 2 := by gcongr
    refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
    norm_num [Nat.factorial]
  · simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Real.rpow_zero, mul_one, add_zero]
    rw [show (4 : ℝ) + 1 - 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num [Nat.factorial]

lemma iv2_c5_x8 (M : ℕ) (hM : 4 ≤ M) (x : ℝ) (hx8 : 8 ≤ x) (hxM : x ≤ 4 * (M : ℝ)) :
    let B : ℝ := 2 * π * (M : ℝ)
    let c : ℝ := B / x
    let h : ℝ := 2 * π / x
    c ^ 5 * ((x ^ 3 / h) * ∫ v in Ioi (0 : ℝ),
      |(((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im| * W_ap M v) ≤ 3 / 100 := by
  refine iv2_c5_bound M hM x (by linarith) hxM 8 (by omega) (by omega) 0 (by norm_num) (by norm_num) (by push_cast; linarith) (3 / 100) ?_
  rintro k' r' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · dsimp only
    rw [show (((8 : ℕ) : ℤ) + 0).toNat = 8 by decide, show (((8 : ℕ) : ℤ) + -1).toNat = 7 by decide,
        show (((8 : ℕ) : ℤ) + -2).toNat = 6 by decide, show (((8 : ℕ) : ℤ) + 1).toNat = 9 by decide,
        show (((8 : ℕ) : ℤ) + 2).toNat = 10 by decide]
    simp only [Real.rpow_zero, mul_one, add_zero, Int.cast_neg, Int.cast_one, Int.cast_zero, Nat.cast_ofNat]
    rw [show (8 : ℝ) + -1 - 3 = (4 : ℕ) by norm_num,
        show (8 : ℝ) - 3 = (5 : ℕ) by norm_num,
        show (8 : ℝ) + 1 - 3 = (6 : ℕ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    norm_num [Nat.factorial]
  · dsimp only
    rw [show (((8 + 1 : ℕ) : ℤ) + 0).toNat = 9 by decide, show (((8 + 1 : ℕ) : ℤ) + -1).toNat = 8 by decide,
        show (((8 + 1 : ℕ) : ℤ) + -2).toNat = 7 by decide, show (((8 + 1 : ℕ) : ℤ) + 1).toNat = 10 by decide,
        show (((8 + 1 : ℕ) : ℤ) + 2).toNat = 11 by decide]
    simp only [Real.rpow_zero, mul_one, add_zero, Int.cast_neg, Int.cast_one, Int.cast_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [show (8 : ℝ) + 1 + -1 - 3 = (5 : ℕ) by norm_num,
        show (8 : ℝ) + 1 - 3 = (6 : ℕ) by norm_num,
        show (8 : ℝ) + 1 + 1 - 3 = (7 : ℕ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    norm_num [Nat.factorial]

lemma iv2_c5_x5 (M : ℕ) (hM : 4 ≤ M) (x : ℝ) (hx5 : 5 ≤ x) (hxM : x ≤ 4 * (M : ℝ)) :
    let B : ℝ := 2 * π * (M : ℝ)
    let c : ℝ := B / x
    let h : ℝ := 2 * π / x
    c ^ 5 * ((x ^ 3 / h) * ∫ v in Ioi (0 : ℝ),
      |(((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im| * W_ap M v) ≤ 17 / 10 := by
  refine iv2_c5_bound M hM x (by linarith) hxM 5 (by omega) (by omega) 0 (by norm_num) (by norm_num) (by push_cast; linarith) (17 / 10) ?_
  rintro k' r' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · dsimp only
    rw [show (((5 : ℕ) : ℤ) + 0).toNat = 5 by decide, show (((5 : ℕ) : ℤ) + -1).toNat = 4 by decide,
        show (((5 : ℕ) : ℤ) + -2).toNat = 3 by decide, show (((5 : ℕ) : ℤ) + 1).toNat = 6 by decide,
        show (((5 : ℕ) : ℤ) + 2).toNat = 7 by decide]
    simp only [Real.rpow_zero, mul_one, add_zero, Int.cast_neg, Int.cast_one, Int.cast_zero, Nat.cast_ofNat]
    rw [show (5 : ℝ) + -1 - 3 = (1 : ℕ) by norm_num,
        show (5 : ℝ) - 3 = (2 : ℕ) by norm_num,
        show (5 : ℝ) + 1 - 3 = (3 : ℕ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    norm_num [Nat.factorial]
  · dsimp only
    rw [show (((5 + 1 : ℕ) : ℤ) + 0).toNat = 6 by decide, show (((5 + 1 : ℕ) : ℤ) + -1).toNat = 5 by decide,
        show (((5 + 1 : ℕ) : ℤ) + -2).toNat = 4 by decide, show (((5 + 1 : ℕ) : ℤ) + 1).toNat = 7 by decide,
        show (((5 + 1 : ℕ) : ℤ) + 2).toNat = 8 by decide]
    simp only [Real.rpow_zero, mul_one, add_zero, Int.cast_neg, Int.cast_one, Int.cast_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [show (5 : ℝ) + 1 + -1 - 3 = (2 : ℕ) by norm_num,
        show (5 : ℝ) + 1 - 3 = (3 : ℕ) by norm_num,
        show (5 : ℝ) + 1 + 1 - 3 = (4 : ℕ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    norm_num [Nat.factorial]

lemma iv2_c5_x45 (M : ℕ) (hM : 4 ≤ M) (x : ℝ) (hx45 : 9 / 2 ≤ x) (hxM : x ≤ 4 * (M : ℝ)) :
    let B : ℝ := 2 * π * (M : ℝ)
    let c : ℝ := B / x
    let h : ℝ := 2 * π / x
    c ^ 5 * ((x ^ 3 / h) * ∫ v in Ioi (0 : ℝ),
      |(((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im| * W_ap M v) ≤ 41 / 10 := by
  refine iv2_c5_bound M hM x hx45 hxM 4 (by omega) (by omega) (1 / 2) (by norm_num) (by norm_num) (by push_cast; linarith) (41 / 10) ?_
  rintro k' r' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · dsimp only
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, Nat.cast_ofNat]
    have hs3 : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 174 / 100 := rpow_half_le _ _ (by norm_num) (by norm_num) (by norm_num)
    have hs4 : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := rpow_half_le _ _ (by norm_num) (by norm_num) (by norm_num)
    have hs5 : (5 : ℝ) ^ (1 / 2 : ℝ) ≤ 224 / 100 := rpow_half_le _ _ (by norm_num) (by norm_num) (by norm_num)
    have hs6 : (6 : ℝ) ^ (1 / 2 : ℝ) ≤ 245 / 100 := rpow_half_le _ _ (by norm_num) (by norm_num) (by norm_num)
    have hs7 : (7 : ℝ) ^ (1 / 2 : ℝ) ≤ 265 / 100 := rpow_half_le _ _ (by norm_num) (by norm_num) (by norm_num)
    have hB : (5 : ℝ) ≤ (8 * (31415 / 10000 : ℝ)) ^ (1 / 2 : ℝ) := le_rpow_half _ _ (by norm_num) (by norm_num) (by norm_num)
    have hB0 : (8 * (31415 / 10000 : ℝ)) ^ ((4 : ℝ) + 1 / 2 + -1 - 3) = (8 * (31415 / 10000 : ℝ)) ^ (1 / 2 : ℝ) := by
      congr 1; norm_num
    have hB1 : (8 * (31415 / 10000 : ℝ)) ^ ((4 : ℝ) + 1 / 2 + 0 - 3) =
        (8 * (31415 / 10000 : ℝ)) * (8 * (31415 / 10000 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) + 1 / 2 + 0 - 3 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
    have hB2 : (8 * (31415 / 10000 : ℝ)) ^ ((4 : ℝ) + 1 / 2 + 1 - 3) =
        (8 * (31415 / 10000 : ℝ)) ^ (2 : ℕ) * (8 * (31415 / 10000 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) + 1 / 2 + 1 - 3 = (2 : ℕ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num), Real.rpow_natCast]
    rw [hB0, hB1, hB2, show ((4 : ℤ) + 0).toNat = 4 by decide, show ((4 : ℤ) + -1).toNat = 3 by decide,
      show ((4 : ℤ) + -2).toNat = 2 by decide, show ((4 : ℤ) + 1).toNat = 5 by decide,
      show ((4 : ℤ) + 2).toNat = 6 by decide]
    simp only [Nat.cast_ofNat]
    rw [show (4 : ℝ) + 1 = 5 by norm_num, show (3 : ℝ) + 1 = 4 by norm_num,
      show (2 : ℝ) + 1 = 3 by norm_num, show (5 : ℝ) + 1 = 6 by norm_num, show (6 : ℝ) + 1 = 7 by norm_num]
    have hb : (11 / 20 : ℝ) * ((Nat.factorial 4 : ℝ) * (5 : ℝ) ^ (1 / 2 : ℝ) / (((4 : ℝ) + 1 / 2) * (8 * (31415 / 10000 : ℝ)) ^ (1 / 2 : ℝ)) +
        (9 / 4 : ℝ) * ((Nat.factorial 3 : ℝ) * (4 : ℝ) ^ (1 / 2 : ℝ) / (((4 : ℝ) + 1 / 2) * (8 * (31415 / 10000 : ℝ)) ^ (1 / 2 : ℝ))) +
        (Nat.factorial 2 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) / (((4 : ℝ) + 1 / 2) * (8 * (31415 / 10000 : ℝ)) ^ (1 / 2 : ℝ))) +
      (5 / 2 : ℝ) * ((Nat.factorial 5 : ℝ) * (6 : ℝ) ^ (1 / 2 : ℝ) / (((4 : ℝ) + 1 / 2) * ((8 * (31415 / 10000 : ℝ)) * (8 * (31415 / 10000 : ℝ)) ^ (1 / 2 : ℝ))) +
        (9 / 4 : ℝ) * ((Nat.factorial 4 : ℝ) * (5 : ℝ) ^ (1 / 2 : ℝ) / (((4 : ℝ) + 1 / 2) * ((8 * (31415 / 10000 : ℝ)) * (8 * (31415 / 10000 : ℝ)) ^ (1 / 2 : ℝ)))) +
        (Nat.factorial 3 : ℝ) * (4 : ℝ) ^ (1 / 2 : ℝ) / (((4 : ℝ) + 1 / 2) * ((8 * (31415 / 10000 : ℝ)) * (8 * (31415 / 10000 : ℝ)) ^ (1 / 2 : ℝ)))) +
      (11 / 20 : ℝ) * ((Nat.factorial 6 : ℝ) * (7 : ℝ) ^ (1 / 2 : ℝ) / (((4 : ℝ) + 1 / 2) * ((8 * (31415 / 10000 : ℝ)) ^ (2 : ℕ) * (8 * (31415 / 10000 : ℝ)) ^ (1 / 2 : ℝ))) +
        (9 / 4 : ℝ) * ((Nat.factorial 5 : ℝ) * (6 : ℝ) ^ (1 / 2 : ℝ) / (((4 : ℝ) + 1 / 2) * ((8 * (31415 / 10000 : ℝ)) ^ (2 : ℕ) * (8 * (31415 / 10000 : ℝ)) ^ (1 / 2 : ℝ)))) +
        (Nat.factorial 4 : ℝ) * (5 : ℝ) ^ (1 / 2 : ℝ) / (((4 : ℝ) + 1 / 2) * ((8 * (31415 / 10000 : ℝ)) ^ (2 : ℕ) * (8 * (31415 / 10000 : ℝ)) ^ (1 / 2 : ℝ)))) ≤
      (11 / 20 : ℝ) * ((Nat.factorial 4 : ℝ) * (224 / 100) / (((4 : ℝ) + 1 / 2) * 5) +
        (9 / 4 : ℝ) * ((Nat.factorial 3 : ℝ) * 2 / (((4 : ℝ) + 1 / 2) * 5)) +
        (Nat.factorial 2 : ℝ) * (174 / 100) / (((4 : ℝ) + 1 / 2) * 5)) +
      (5 / 2 : ℝ) * ((Nat.factorial 5 : ℝ) * (245 / 100) / (((4 : ℝ) + 1 / 2) * ((8 * (31415 / 10000 : ℝ)) * 5)) +
        (9 / 4 : ℝ) * ((Nat.factorial 4 : ℝ) * (224 / 100) / (((4 : ℝ) + 1 / 2) * ((8 * (31415 / 10000 : ℝ)) * 5))) +
        (Nat.factorial 3 : ℝ) * 2 / (((4 : ℝ) + 1 / 2) * ((8 * (31415 / 10000 : ℝ)) * 5))) +
      (11 / 20 : ℝ) * ((Nat.factorial 6 : ℝ) * (265 / 100) / (((4 : ℝ) + 1 / 2) * ((8 * (31415 / 10000 : ℝ)) ^ (2 : ℕ) * 5)) +
        (9 / 4 : ℝ) * ((Nat.factorial 5 : ℝ) * (245 / 100) / (((4 : ℝ) + 1 / 2) * ((8 * (31415 / 10000 : ℝ)) ^ (2 : ℕ) * 5))) +
        (Nat.factorial 4 : ℝ) * (224 / 100) / (((4 : ℝ) + 1 / 2) * ((8 * (31415 / 10000 : ℝ)) ^ (2 : ℕ) * 5))) := by
      gcongr
    refine hb.trans ?_
    norm_num [Nat.factorial]
  · dsimp only
    rw [show (((4 + 1 : ℕ) : ℤ) + 0).toNat = 5 by decide, show (((4 + 1 : ℕ) : ℤ) + -1).toNat = 4 by decide,
        show (((4 + 1 : ℕ) : ℤ) + -2).toNat = 3 by decide, show (((4 + 1 : ℕ) : ℤ) + 1).toNat = 6 by decide,
        show (((4 + 1 : ℕ) : ℤ) + 2).toNat = 7 by decide]
    simp only [Real.rpow_zero, mul_one, add_zero, Int.cast_neg, Int.cast_one, Int.cast_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [show (4 : ℝ) + 1 + -1 - 3 = (1 : ℕ) by norm_num,
        show (4 : ℝ) + 1 - 3 = (2 : ℕ) by norm_num,
        show (4 : ℝ) + 1 + 1 - 3 = (3 : ℕ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    norm_num [Nat.factorial]


/-! ### `T_0` antitonicity via Abel-Plana (`M >= 4`, `9/2 <= x <= 4*M`) -/

lemma ap_split_nonneg_of_tail_bounds (M : ℕ) (hM : 0 < M) (x : ℝ) (hx0 : 0 < x)
    (R L : ℝ → ℝ)
    (hR_int : IntegrableOn (fun v => R v * W_ap M v) (Ioi 0) volume)
    (hL_int : IntegrableOn (fun v => L v * W_ap M v) (Ioi 0) volume)
    (hbound : (∫ v in Ioc (π / x) (3 * π / (2 * x)), |R v| * W_ap M v) +
        (∫ v in Ioi (3 * π / (2 * x)), |R v| * W_ap M v) +
        (∫ v in Ioi (0 : ℝ), |L v| * W_ap M v) ≤
        ∫ v in (0 : ℝ)..(π / x), R v * W_ap M v) :
    0 ≤ ∫ v in Ioi (0 : ℝ), (R v - L v) * W_ap M v := by
  have h1 : (∫ v in Ioi (0 : ℝ), (R v - L v) * W_ap M v) =
      (∫ v in Ioi (0 : ℝ), R v * W_ap M v) - (∫ v in Ioi (0 : ℝ), L v * W_ap M v) := by
    rw [← MeasureTheory.integral_sub hR_int hL_int]
    congr 1; funext v; ring
  rw [h1]
  have hp1 : 0 ≤ π / x := by positivity
  have hp2 : π / x ≤ 3 * π / (2 * x) := by
    have : 0 < π / x := by positivity
    have : 3 * π / (2 * x) = (3 / 2 : ℝ) * (π / x) := by ring
    linarith
  have hR_split : (∫ v in Ioi (0 : ℝ), R v * W_ap M v) =
      (∫ v in (0 : ℝ)..(π / x), R v * W_ap M v) +
      (∫ v in Ioc (π / x) (3 * π / (2 * x)), R v * W_ap M v) +
      (∫ v in Ioi (3 * π / (2 * x)), R v * W_ap M v) := by
    have hunion1 : Ioi (0 : ℝ) = Ioc 0 (3 * π / (2 * x)) ∪ Ioi (3 * π / (2 * x)) :=
      (Set.Ioc_union_Ioi_eq_Ioi (hp1.trans hp2)).symm
    have hunion2 : Ioc (0 : ℝ) (3 * π / (2 * x)) = Ioc 0 (π / x) ∪ Ioc (π / x) (3 * π / (2 * x)) :=
      (Set.Ioc_union_Ioc_eq_Ioc hp1 hp2).symm
    rw [hunion1, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hR_int.mono_set (fun v hv => hv.1)) (hR_int.mono_set (fun v hv => (hp1.trans hp2).trans_lt hv)),
      hunion2, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le (le_refl _)) measurableSet_Ioc
      (hR_int.mono_set (fun v hv => hv.1)) (hR_int.mono_set (fun v hv => hp1.trans_lt hv.1)),
      intervalIntegral.integral_of_le hp1]
  have hA : -(∫ v in Ioc (π / x) (3 * π / (2 * x)), |R v| * W_ap M v) ≤
      ∫ v in Ioc (π / x) (3 * π / (2 * x)), R v * W_ap M v := by
    have habs : |∫ v in Ioc (π / x) (3 * π / (2 * x)), R v * W_ap M v| ≤
        ∫ v in Ioc (π / x) (3 * π / (2 * x)), |R v| * W_ap M v := by
      refine (MeasureTheory.abs_integral_le_integral_abs).trans_eq ?_
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc ?_
      intro v hv; dsimp only; rw [abs_mul, abs_of_nonneg (W_ap_nonneg M hM v (hp1.trans_lt hv.1))]
    exact (abs_le.mp habs).1
  have hB : -(∫ v in Ioi (3 * π / (2 * x)), |R v| * W_ap M v) ≤
      ∫ v in Ioi (3 * π / (2 * x)), R v * W_ap M v := by
    have habs : |∫ v in Ioi (3 * π / (2 * x)), R v * W_ap M v| ≤
        ∫ v in Ioi (3 * π / (2 * x)), |R v| * W_ap M v := by
      refine (MeasureTheory.abs_integral_le_integral_abs).trans_eq ?_
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
      intro v hv; dsimp only; rw [abs_mul, abs_of_nonneg (W_ap_nonneg M hM v ((hp1.trans hp2).trans_lt hv))]
    exact (abs_le.mp habs).1
  have hL : ∫ v in Ioi (0 : ℝ), L v * W_ap M v ≤ ∫ v in Ioi (0 : ℝ), |L v| * W_ap M v := by
    have habs : |∫ v in Ioi (0 : ℝ), L v * W_ap M v| ≤ ∫ v in Ioi (0 : ℝ), |L v| * W_ap M v := by
      refine (MeasureTheory.abs_integral_le_integral_abs).trans_eq ?_
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
      intro v hv; dsimp only; rw [abs_mul, abs_of_nonneg (W_ap_nonneg M hM v hv)]
    exact (abs_le.mp habs).2
  linarith

lemma T0_principal_lower (M : ℕ) (hM : 4 ≤ M) (x c_lo : ℝ) (hx45 : 9 / 2 ≤ x)
    (hclo_pos : 157 / 100 ≤ c_lo) (hclo : c_lo ≤ 2 * π * (M : ℝ) / x)
    (hR_int : IntegrableOn (fun v : ℝ => ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ)).im * W_ap M v) (Ioi (0 : ℝ)) volume) :
    let R : ℝ → ℝ := fun v => ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ)).im
    let c : ℝ := 2 * π * (M : ℝ) / x
    let h : ℝ := 2 * π / x
    (4 / 5 : ℝ) * (8 / 9) ^ 3 * 2 / (1 + 1 / c_lo ^ 2) ^ 2 ≤
      c ^ 3 * ((x / h) * ∫ v in (0 : ℝ)..(π / x), R v * W_ap M v) := by
  dsimp only
  let B : ℝ := 2 * π * (M : ℝ)
  let c : ℝ := B / x
  let h : ℝ := 2 * π / x
  let R : ℝ → ℝ := fun v => ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ)).im
  have hx0 : 0 < x := by linarith
  have hB : 0 < B := by dsimp only [B]; positivity
  have hc0 : 0 < c := div_pos hB hx0
  have hh0 : 0 < h := by dsimp only [h]; positivity
  have hc_ge : c_lo ≤ c := hclo
  have hmono : (∫ v in (0 : ℝ)..(π / x), (4 / 5 : ℝ) * Real.sin (x * v) * (2 * π * v * Real.exp (-(9 / 8) * c * (x * v)))) ≤
      ∫ v in (0 : ℝ)..(π / x), R v * W_ap M v := by
    have hiL : IntervalIntegrable (fun v => (4 / 5 : ℝ) * Real.sin (x * v) * (2 * π * v * Real.exp (-(9 / 8) * c * (x * v)))) volume 0 (π / x) :=
      (by fun_prop : Continuous _).intervalIntegrable 0 (π / x)
    rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity)]
    apply setIntegral_mono_on (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity) |>.mp hiL)
      (hR_int.mono_set (fun v hv => hv.1)) measurableSet_Ioc
    intro v hv
    have hv0 : 0 < v := hv.1
    have h1 := im_fc0_lower_on_Ioc x v hx45 hv0 hv.2
    have h2 := W_ap_lower_r1 M (by omega) v hv0
    have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
    have hexp : Real.exp (-(9 / 8) * c * (x * v)) ≤ Real.exp (-2 * π * ((M : ℝ) + 1 / 2) * v) := by
      apply Real.exp_le_exp.mpr
      have hcx : c * x = 2 * π * (M : ℝ) := by dsimp only [c, B]; field_simp [hx0.ne']
      have heq : -(9 / 8) * c * (x * v) = -(9 / 8) * (M : ℝ) * (2 * π * v) := by
        calc -(9 / 8) * c * (x * v) = -(9 / 8) * (c * x) * v := by ring
          _ = -(9 / 8) * (2 * π * (M : ℝ)) * v := by rw [hcx]
          _ = _ := by ring
      have htarget : -2 * π * ((M : ℝ) + 1 / 2) * v = -((M : ℝ) + 1 / 2) * (2 * π * v) := by ring
      have h2pv : 0 < 2 * π * v := by positivity
      nlinarith only [heq, htarget, h2pv, hM4]
    have hW_lo : 2 * π * v * Real.exp (-(9 / 8) * c * (x * v)) ≤ W_ap M v :=
      (mul_le_mul_of_nonneg_left hexp (by positivity)).trans h2
    have hsin_nn : 0 ≤ (4 / 5 : ℝ) * Real.sin (x * v) :=
      mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ((le_div_iff₀' hx0).mp hv.2))
    exact mul_le_mul h1 hW_lo (by positivity) (hsin_nn.trans h1)
  have hcov : (x / h) * (∫ v in (0 : ℝ)..(π / x), (4 / 5 : ℝ) * Real.sin (x * v) * (2 * π * v * Real.exp (-(9 / 8) * c * (x * v)))) =
      (4 / 5 : ℝ) * ∫ u in (0 : ℝ)..π, u * Real.sin u * Real.exp (-(9 / 8) * c * u) := by
    have hfun : (fun v : ℝ => (4 / 5 : ℝ) * Real.sin (x * v) * (2 * π * v * Real.exp (-(9 / 8) * c * (x * v)))) =
        fun v => ((4 / 5 : ℝ) * h) * ((x * v) * Real.sin (x * v) * Real.exp (-(9 / 8) * c * (x * v))) := by
      funext v; dsimp only [h]; field_simp [hx0.ne']
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun u => u * Real.sin u * Real.exp (-(9 / 8) * c * u)) hx0.ne']
    simp only [mul_zero, mul_div_cancel₀ _ hx0.ne', smul_eq_mul]
    set I := ∫ u in (0 : ℝ)..π, u * Real.sin u * Real.exp (-(9 / 8) * c * u)
    field_simp [hx0.ne', hh0.ne']
  have hJ1 := integral_J1 ((9 / 8) * c) (by positivity)
  have hJ1_ge : 2 * ((9 / 8) * c) / (((9 / 8) * c) ^ 2 + 1) ^ 2 ≤
      ∫ u in (0 : ℝ)..π, u * Real.sin u * Real.exp (-(9 / 8) * c * u) := by
    have hrew : (fun u : ℝ => u * Real.sin u * Real.exp (-(9 / 8) * c * u)) =
        fun u => u * Real.sin u * Real.exp (-((9 / 8) * c) * u) := by funext u; congr 2; ring
    rw [hrew, hJ1]
    have h1 : 0 ≤ 2 * ((9 / 8) * c) / (((9 / 8) * c) ^ 2 + 1) ^ 2 * Real.exp (-((9 / 8) * c) * π) := by positivity
    have h2 : 0 ≤ π / (((9 / 8) * c) ^ 2 + 1) * Real.exp (-((9 / 8) * c) * π) := by positivity
    linarith
  have hstep1 : c ^ 3 * ((4 / 5 : ℝ) * (2 * ((9 / 8) * c) / (((9 / 8) * c) ^ 2 + 1) ^ 2)) ≤
      c ^ 3 * ((x / h) * ∫ v in (0 : ℝ)..(π / x), R v * W_ap M v) := by
    have ha := mul_le_mul_of_nonneg_left hmono (show 0 ≤ x / h by positivity)
    rw [hcov] at ha
    have hb := mul_le_mul_of_nonneg_left hJ1_ge (by norm_num : (0 : ℝ) ≤ 4 / 5)
    exact mul_le_mul_of_nonneg_left (hb.trans ha) (by positivity)
  refine le_trans ?_ hstep1
  have hc98 : c_lo ≤ (9 / 8) * c := by linarith
  have halg : c ^ 3 * ((4 / 5 : ℝ) * (2 * ((9 / 8) * c) / (((9 / 8) * c) ^ 2 + 1) ^ 2)) =
      (4 / 5 : ℝ) * (8 / 9) ^ 3 * 2 / (1 + 1 / ((9 / 8) * c) ^ 2) ^ 2 := by
    field_simp [hc0.ne']
  rw [halg]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have h1 : 1 / ((9 / 8) * c) ^ 2 ≤ 1 / c_lo ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hc98 2)
  have h2 : 0 ≤ 1 + 1 / ((9 / 8) * c) ^ 2 := by positivity
  exact pow_le_pow_left₀ h2 (by linarith) 2

lemma T0_tailA_bound (M : ℕ) (hM : 4 ≤ M) (x c_lo e1_ub : ℝ) (hx45 : 9 / 2 ≤ x)
    (hclo_pos : 157 / 100 ≤ c_lo) (hclo : c_lo ≤ 2 * π * (M : ℝ) / x)
    (he1_ub : Real.exp (-(c_lo * (31415 / 10000 : ℝ))) ≤ e1_ub) (he1_lt : e1_ub < 1)
    (hR_int : IntegrableOn (fun v : ℝ => ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ)).im * W_ap M v) (Ioi (0 : ℝ)) volume) :
    let R : ℝ → ℝ := fun v => ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ)).im
    let c : ℝ := 2 * π * (M : ℝ) / x
    let h : ℝ := 2 * π / x
    c ^ 3 * ((x / h) * ∫ v in Ioc (π / x) (3 * π / (2 * x)), |R v| * W_ap M v) ≤
      c_lo ^ 3 * (1 / (1 - e1_ub) ^ 2) * e1_ub * ((31416 / 10000 : ℝ) / ((27 / 32) * c_lo) + 1 / ((27 / 32) * c_lo) ^ 2) := by
  dsimp only
  let B : ℝ := 2 * π * (M : ℝ)
  let c : ℝ := B / x
  let h : ℝ := 2 * π / x
  let R : ℝ → ℝ := fun v => ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ)).im
  have hx0 : 0 < x := by linarith
  have hB : 0 < B := by dsimp only [B]; positivity
  have hc0 : 0 < c := div_pos hB hx0
  have hh0 : 0 < h := by dsimp only [h]; positivity
  have hc_ge : c_lo ≤ c := hclo
  have hh_le : h ≤ c / 4 := by
    dsimp only [h, c, B]
    have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
    rw [div_div, div_le_div_iff₀ hx0 (by positivity)]
    have h2px : 0 < 2 * π * x := by positivity
    have h1 : 2 * π * (x * 4) = 4 * (2 * π * x) := by ring
    have h2 : 2 * π * (M : ℝ) * x = (M : ℝ) * (2 * π * x) := by ring
    nlinarith only [h1, h2, h2px, hM4]
  have hec_le : Real.exp (-c * π) ≤ e1_ub := by
    have : Real.exp (-c * π) ≤ Real.exp (-(c_lo * (31415 / 10000 : ℝ))) :=
      Real.exp_le_exp.mpr (by nlinarith only [Real.pi_gt_d4, hc_ge, hclo_pos])
    exact this.trans he1_ub
  have h1e_pos : 0 < 1 - e1_ub := by linarith
  have hp1 : 0 ≤ π / x := by positivity
  have hp2 : π / x ≤ 3 * π / (2 * x) := by
    have : 0 < π / x := by positivity
    have : 3 * π / (2 * x) = (3 / 2 : ℝ) * (π / x) := by ring
    linarith
  have hpw : ∀ v ∈ Ioc (π / x) (3 * π / (2 * x)),
      |R v| * W_ap M v ≤
      (1 / (1 - e1_ub) ^ 2) * Real.exp (-c * π) * h *
        ((x * v) * Real.exp (-(27 / 32) * c * (x * v - π))) := by
    intro v hv
    have hv0 : 0 < v := hp1.trans_lt hv.1
    let t : ℝ := x * v - π
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith [(div_lt_iff₀ hx0).mp hv.1]
    have ht_hi : t ≤ π / 2 := by
      dsimp only [t]
      have h2 := (le_div_iff₀ (show 0 < 2 * x by positivity)).mp hv.2
      linarith
    have hR_le : |R v| ≤ Real.exp (π ^ 2 / (2 * x) + (5 / 8) * h * t) := by
      dsimp only [R]; rw [im_fc0_one_add_mul_I, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have h1 : (1 + v ^ 2) ^ (x / 2) * |Real.sin (x * Real.arctan v)| ≤ (1 + v ^ 2) ^ (x / 2) :=
        mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) (Real.abs_sin_le_one _)
      refine h1.trans ?_
      rw [Real.rpow_def_of_pos (by positivity : 0 < 1 + v ^ 2)]
      apply Real.exp_le_exp.mpr
      have hlog := (log_one_add_bounds (v ^ 2) (sq_nonneg v)).2
      have hxv_eq : x * v = π + t := by dsimp only [t]; ring
      have hsq : (x * v) ^ 2 ≤ π ^ 2 + (5 / 2) * π * t := by
        rw [hxv_eq]; nlinarith only [ht0, ht_hi]
      have h2 : v ^ 2 * (x / 2) = (x * v) ^ 2 / (2 * x) := by field_simp [hx0.ne']
      have h3 : (π ^ 2 + (5 / 2) * π * t) / (2 * x) = π ^ 2 / (2 * x) + (5 / 8) * h * t := by
        dsimp only [h]; field_simp [hx0.ne']; ring
      calc
        Real.log (1 + v ^ 2) * (x / 2) ≤ v ^ 2 * (x / 2) := mul_le_mul_of_nonneg_right hlog (by linarith)
        _ = (x * v) ^ 2 / (2 * x) := h2
        _ ≤ (π ^ 2 + (5 / 2) * π * t) / (2 * x) := div_le_div_of_nonneg_right hsq (by positivity)
        _ = π ^ 2 / (2 * x) + (5 / 8) * h * t := h3
    have hW_le := W_ap_upper_tail M (by omega) v hv0
    have hBv_ge : c * π ≤ 2 * π * (M : ℝ) * v := by
      have hcx : c * x = 2 * π * (M : ℝ) := by dsimp only [c, B]; field_simp [hx0.ne']
      have hxv : π ≤ x * v := by linarith [(div_lt_iff₀ hx0).mp hv.1]
      have := mul_le_mul_of_nonneg_left hxv hc0.le
      calc c * π ≤ c * (x * v) := this
        _ = (c * x) * v := by ring
        _ = 2 * π * (M : ℝ) * v := by rw [hcx]
    have hden_ge : (1 - e1_ub) ^ 2 ≤ (1 - Real.exp (-2 * π * (M : ℝ) * v)) ^ 2 := by
      have h1 : Real.exp (-2 * π * (M : ℝ) * v) ≤ Real.exp (-c * π) := Real.exp_le_exp.mpr (by linarith)
      exact pow_le_pow_left₀ h1e_pos.le (by linarith) 2
    have hW2 : W_ap M v ≤ Real.exp (-2 * π * (M : ℝ) * v) * (2 * π * v / (1 + π * v)) / (1 - e1_ub) ^ 2 := by
      have hnum_nn : 0 ≤ Real.exp (-2 * π * (M : ℝ) * v) * (2 * π * v / (1 + π * v)) :=
        mul_nonneg (Real.exp_nonneg _)
          (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hv0.le)
            (add_nonneg zero_le_one (mul_nonneg Real.pi_pos.le hv0.le)))
      exact hW_le.trans (div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos h1e_pos) hden_ge)
    have hy_ub : π ^ 2 / (2 * x) ≤ 5 / 4 := by
      have : π ^ 2 ≤ (3.1416 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hexp_y : Real.exp (π ^ 2 / (2 * x)) ≤ 1 + π * v := by
      have h1 := exp_le_one_add_two_mul (π ^ 2 / (2 * x)) (by positivity) hy_ub
      have h2 : 2 * (π ^ 2 / (2 * x)) ≤ π * v := by
        have hxv : π ≤ x * v := by linarith [(div_lt_iff₀ hx0).mp hv.1]
        have := mul_le_mul_of_nonneg_left hxv Real.pi_pos.le
        rw [show 2 * (π ^ 2 / (2 * x)) = π ^ 2 / x by ring, div_le_iff₀ hx0]
        nlinarith
      linarith
    have hprod := mul_le_mul hR_le hW2 (W_ap_nonneg M (by omega) v hv0) (Real.exp_nonneg _)
    refine hprod.trans ?_
    have hBv_eq : -2 * π * (M : ℝ) * v = -c * π + (-c * t) := by
      have hcx : c * x = 2 * π * (M : ℝ) := by dsimp only [c, B]; field_simp [hx0.ne']
      dsimp only [t]; linear_combination v * hcx
    have hexp_comb : Real.exp (π ^ 2 / (2 * x) + (5 / 8) * h * t) * Real.exp (-2 * π * (M : ℝ) * v) ≤
        Real.exp (π ^ 2 / (2 * x)) * Real.exp (-c * π) * Real.exp (-(27 / 32) * c * t) := by
      rw [hBv_eq, ← Real.exp_add]
      have : Real.exp (π ^ 2 / (2 * x)) * Real.exp (-c * π) * Real.exp (-(27 / 32) * c * t) =
          Real.exp (π ^ 2 / (2 * x) + (-c * π) + (-(27 / 32) * c * t)) := by rw [Real.exp_add, Real.exp_add]
      rw [this]
      exact Real.exp_le_exp.mpr (by nlinarith only [hh_le, ht0])
    have hdiv_y : Real.exp (π ^ 2 / (2 * x)) / (1 + π * v) ≤ 1 :=
      (div_le_one (by positivity)).mpr hexp_y
    have h2piv : 2 * π * v = h * (x * v) := by dsimp only [h]; field_simp [hx0.ne']
    have hrew : Real.exp (π ^ 2 / (2 * x) + (5 / 8) * h * t) *
          (Real.exp (-2 * π * (M : ℝ) * v) * (2 * π * v / (1 + π * v)) / (1 - e1_ub) ^ 2) =
        (Real.exp (π ^ 2 / (2 * x) + (5 / 8) * h * t) * Real.exp (-2 * π * (M : ℝ) * v)) *
          ((2 * π * v / (1 + π * v)) / (1 - e1_ub) ^ 2) := by ring
    rw [hrew]
    calc
      _ ≤ (Real.exp (π ^ 2 / (2 * x)) * Real.exp (-c * π) * Real.exp (-(27 / 32) * c * t)) *
          ((2 * π * v / (1 + π * v)) / (1 - e1_ub) ^ 2) :=
          mul_le_mul_of_nonneg_right hexp_comb (by positivity)
      _ = (Real.exp (π ^ 2 / (2 * x)) / (1 + π * v)) *
          ((1 / (1 - e1_ub) ^ 2) * Real.exp (-c * π) * h * ((x * v) * Real.exp (-(27 / 32) * c * t))) := by
          rw [h2piv]; simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ 1 * ((1 / (1 - e1_ub) ^ 2) * Real.exp (-c * π) * h * ((x * v) * Real.exp (-(27 / 32) * c * t))) :=
          mul_le_mul_of_nonneg_right hdiv_y (by positivity)
      _ = _ := one_mul _
  have hi_maj : IntegrableOn (fun v => (1 / (1 - e1_ub) ^ 2) * Real.exp (-c * π) * h *
      ((x * v) * Real.exp (-(27 / 32) * c * (x * v - π)))) (Ioc (π / x) (3 * π / (2 * x))) volume :=
    (by fun_prop : Continuous _).integrableOn_Ioc
  have hi_lhs : IntegrableOn (fun v => |R v| * W_ap M v) (Ioc (π / x) (3 * π / (2 * x))) volume := by
    have ha : IntegrableOn (fun v => |R v * W_ap M v|) (Ioc (π / x) (3 * π / (2 * x))) volume :=
      (hR_int.mono_set (fun v (hv : v ∈ Ioc (π / x) (3 * π / (2 * x))) => hp1.trans_lt hv.1)).abs
    exact IntegrableOn.congr_fun ha (fun v hv => by rw [abs_mul, abs_of_nonneg (W_ap_nonneg M (by omega) v (hp1.trans_lt hv.1))]) measurableSet_Ioc
  have hint_le := setIntegral_mono_on hi_lhs hi_maj measurableSet_Ioc hpw
  have hcov : (x / h) * (∫ v in Ioc (π / x) (3 * π / (2 * x)),
      (1 / (1 - e1_ub) ^ 2) * Real.exp (-c * π) * h * ((x * v) * Real.exp (-(27 / 32) * c * (x * v - π)))) ≤
      (1 / (1 - e1_ub) ^ 2) * Real.exp (-c * π) * (π / ((27 / 32) * c) + 1 / ((27 / 32) * c) ^ 2) := by
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hp2,
      intervalIntegral.integral_comp_mul_left (fun u => u * Real.exp (-(27 / 32) * c * (u - π))) hx0.ne']
    simp only [mul_div_cancel₀ _ hx0.ne', show x * (3 * π / (2 * x)) = 3 * π / 2 by field_simp [hx0.ne'], smul_eq_mul]
    have hshift : (∫ u in π..(3 * π / 2), u * Real.exp (-(27 / 32) * c * (u - π))) =
        ∫ t in (0 : ℝ)..(π / 2), (π + t) * Real.exp (-((27 / 32) * c) * t) := by
      have h1 := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := π / 2)
        (fun u => u * Real.exp (-(27 / 32) * c * (u - π))) π
      rw [zero_add, show π / 2 + π = 3 * π / 2 by ring] at h1
      rw [← h1]
      apply intervalIntegral.integral_congr; intro t _; ring_nf
    rw [hshift, intervalIntegral.integral_of_le (by positivity)]
    have hext : (∫ t in Ioc (0 : ℝ) (π / 2), (π + t) * Real.exp (-((27 / 32) * c) * t)) ≤
        ∫ t in Ioi (0 : ℝ), (π + t) * Real.exp (-((27 / 32) * c) * t) := by
      have hint_ioi : IntegrableOn (fun t : ℝ => (π + t) * Real.exp (-((27 / 32) * c) * t)) (Ioi 0) volume := by
        have h1 := Integrable.const_mul (integrableOn_pow_mul_exp_neg_Ioi 0 ((27 / 32) * c) (by positivity)) π
        have h2 := integrableOn_pow_mul_exp_neg_Ioi 1 ((27 / 32) * c) (by positivity)
        exact IntegrableOn.congr_fun (Integrable.add h1 h2) (fun t _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
      have hun : Ioi (0 : ℝ) = Ioc 0 (π / 2) ∪ Ioi (π / 2) := (Set.Ioc_union_Ioi_eq_Ioi (by positivity)).symm
      rw [hun, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_ioi.mono_set (fun t ht => ht.1)) (hint_ioi.mono_set (fun t ht => lt_trans (by positivity : (0 : ℝ) < π / 2) ht))]
      have htail_nn : 0 ≤ ∫ t in Ioi (π / 2), (π + t) * Real.exp (-((27 / 32) * c) * t) :=
        MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun t ht => by
          have : 0 < t := lt_trans (by positivity) ht
          positivity)
      linarith
    have hmul_eq : (x / h) * ((1 / (1 - e1_ub) ^ 2) * Real.exp (-c * π) * h *
        (x⁻¹ * ∫ t in Ioc (0 : ℝ) (π / 2), (π + t) * Real.exp (-((27 / 32) * c) * t))) =
        (1 / (1 - e1_ub) ^ 2) * Real.exp (-c * π) *
        ∫ t in Ioc (0 : ℝ) (π / 2), (π + t) * Real.exp (-((27 / 32) * c) * t) := by
      set I := ∫ t in Ioc (0 : ℝ) (π / 2), (π + t) * Real.exp (-((27 / 32) * c) * t)
      field_simp [hx0.ne', hh0.ne']
    rw [hmul_eq, ← integral_shifted_u1_Ioi π ((27 / 32) * c) (by positivity)]
    exact mul_le_mul_of_nonneg_left hext (by positivity)
  have hstep1 := (mul_le_mul_of_nonneg_left hint_le (show 0 ≤ x / h by positivity)).trans hcov
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (show 0 ≤ c ^ 3 by positivity)
  refine hstep2.trans ?_
  have hdec : c ^ 3 * Real.exp (-c * π) ≤ c_lo ^ 3 * Real.exp (-c_lo * π) := by
    have := pow_mul_exp_neg_antitone 3 (by omega) π c_lo c Real.pi_pos
      (by rw [div_le_iff₀ Real.pi_pos]; push_cast; nlinarith only [Real.pi_gt_d4, hclo_pos]) hc_ge
    simpa [mul_comm] using this
  have hexp_c : Real.exp (-c_lo * π) ≤ e1_ub :=
    (Real.exp_le_exp.mpr (by nlinarith only [Real.pi_gt_d4, hclo_pos])).trans he1_ub
  have hdec2 : c ^ 3 * Real.exp (-c * π) ≤ c_lo ^ 3 * e1_ub :=
    hdec.trans (mul_le_mul_of_nonneg_left hexp_c (by positivity))
  have hlin_le : π / ((27 / 32) * c) + 1 / ((27 / 32) * c) ^ 2 ≤
      (31416 / 10000 : ℝ) / ((27 / 32) * c_lo) + 1 / ((27 / 32) * c_lo) ^ 2 := by
    have ha : π / ((27 / 32) * c) ≤ (31416 / 10000 : ℝ) / ((27 / 32) * c_lo) :=
      div_le_div₀ (by norm_num) (by linarith [Real.pi_lt_d4]) (by positivity) (by linarith)
    have hb : 1 / ((27 / 32) * c) ^ 2 ≤ 1 / ((27 / 32) * c_lo) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    linarith
  have hrew : c ^ 3 * ((1 / (1 - e1_ub) ^ 2) * Real.exp (-c * π) * (π / ((27 / 32) * c) + 1 / ((27 / 32) * c) ^ 2)) =
      (1 / (1 - e1_ub) ^ 2) * (c ^ 3 * Real.exp (-c * π)) * (π / ((27 / 32) * c) + 1 / ((27 / 32) * c) ^ 2) := by ring
  rw [hrew]
  calc
    (1 / (1 - e1_ub) ^ 2) * (c ^ 3 * Real.exp (-c * π)) * (π / ((27 / 32) * c) + 1 / ((27 / 32) * c) ^ 2)
      ≤ (1 / (1 - e1_ub) ^ 2) * (c_lo ^ 3 * e1_ub) *
        ((31416 / 10000 : ℝ) / ((27 / 32) * c_lo) + 1 / ((27 / 32) * c_lo) ^ 2) := by
        have : 0 ≤ c ^ 3 * Real.exp (-c * π) := by positivity
        have : 0 ≤ π / ((27 / 32) * c) + 1 / ((27 / 32) * c) ^ 2 := by positivity
        have : 0 ≤ c_lo ^ 3 * e1_ub := mul_nonneg (by positivity) ((Real.exp_nonneg _).trans he1_ub)
        gcongr
    _ = _ := by ring

lemma T0_tailB_bound (M : ℕ) (hM : 4 ≤ M) (x c_lo x_lo e2_ub exp94_ub : ℝ) (hx45 : 9 / 2 ≤ x)
    (hclo_pos : 157 / 100 ≤ c_lo) (hclo : c_lo ≤ 2 * π * (M : ℝ) / x) (hxlo : x_lo ≤ x) (hxlo_pos : 9 / 2 ≤ x_lo)
    (he2_ub : Real.exp (-((3 / 2 : ℝ) * c_lo * (31415 / 10000 : ℝ))) ≤ e2_ub) (he2_lt : e2_ub < 1)
    (hexp94 : Real.exp (9 / 4 * ((31416 / 10000 : ℝ) ^ 2 / (2 * x_lo))) ≤ exp94_ub)
    (hR_int : IntegrableOn (fun v : ℝ => ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ)).im * W_ap M v) (Ioi (0 : ℝ)) volume) :
    let R : ℝ → ℝ := fun v => ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ)).im
    let c : ℝ := 2 * π * (M : ℝ) / x
    let h : ℝ := 2 * π / x
    c ^ 3 * ((x / h) * ∫ v in Ioi (3 * π / (2 * x)), |R v| * W_ap M v) ≤
      c_lo ^ 3 * (1 / (1 - e2_ub) ^ 2) * exp94_ub * e2_ub *
        ((3 / 2) * (31416 / 10000 : ℝ) / (c_lo - 1 / 2) + 1 / (c_lo - 1 / 2) ^ 2) := by
  dsimp only
  let B : ℝ := 2 * π * (M : ℝ)
  let c : ℝ := B / x
  let h : ℝ := 2 * π / x
  let R : ℝ → ℝ := fun v => ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ)).im
  have hx0 : 0 < x := by linarith
  have hB : 0 < B := by dsimp only [B]; positivity
  have hc0 : 0 < c := div_pos hB hx0
  have hh0 : 0 < h := by dsimp only [h]; positivity
  have hc_ge : c_lo ≤ c := hclo
  have hec_le : Real.exp (-(3 / 2) * c * π) ≤ e2_ub :=
    (Real.exp_le_exp.mpr (by nlinarith only [Real.pi_gt_d4, hc_ge, hclo_pos])).trans he2_ub
  have h1e_pos : 0 < 1 - e2_ub := by linarith
  have hpw : ∀ v ∈ Ioi (3 * π / (2 * x)),
      |R v| * W_ap M v ≤
      (1 / (1 - e2_ub) ^ 2) * exp94_ub * Real.exp (-(3 / 2) * c * π) * h *
        ((x * v) * Real.exp (-(c - 1 / 2) * (x * v - 3 * π / 2))) := by
    intro v hv
    have hv_gt : 3 * π / (2 * x) < v := hv
    have hv0 : 0 < v := lt_trans (by positivity) hv_gt
    let v0 : ℝ := 3 * π / (2 * x)
    let t : ℝ := x * v - 3 * π / 2
    have ht0 : 0 ≤ t := by
      dsimp only [t]; linarith [(div_lt_iff₀ (show 0 < 2 * x by positivity)).mp hv_gt]
    have hR_le : |R v| ≤ exp94_ub * Real.exp (t / 2) := by
      dsimp only [R]; rw [im_fc0_one_add_mul_I, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have h1 : (1 + v ^ 2) ^ (x / 2) * |Real.sin (x * Real.arctan v)| ≤ (1 + v ^ 2) ^ (x / 2) :=
        mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) (Real.abs_sin_le_one _)
      refine h1.trans ?_
      rw [Real.rpow_def_of_pos (by positivity : 0 < 1 + v ^ 2)]
      have htan := half_log_one_add_sq_tangent v v0 (by dsimp only [v0]; positivity) hv_gt.le
      have hlog0 := (log_one_add_bounds (v0 ^ 2) (sq_nonneg v0)).2
      have hx_tan : Real.log (1 + v ^ 2) * (x / 2) ≤ (9 / 4) * ((31416 / 10000 : ℝ) ^ 2 / (2 * x_lo)) + t / 2 := by
        have hxv0 : x * (v - v0) = t := by dsimp only [v0, t]; field_simp [hx0.ne']
        have hv0sq : x * ((1 / 2) * v0 ^ 2) = (9 / 4) * (π ^ 2 / (2 * x)) := by
          dsimp only [v0]; field_simp [hx0.ne']; ring
        have hy_le : π ^ 2 / (2 * x) ≤ (31416 / 10000 : ℝ) ^ 2 / (2 * x_lo) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ Real.pi_pos.le (by linarith [Real.pi_lt_d4]) 2) (by positivity) (by linarith)
        have hstep := mul_le_mul_of_nonneg_left htan hx0.le
        have hstep2 : x * ((1 / 2) * Real.log (1 + v0 ^ 2)) ≤ x * ((1 / 2) * v0 ^ 2) := by nlinarith
        nlinarith
      calc
        Real.exp (Real.log (1 + v ^ 2) * (x / 2))
          ≤ Real.exp ((9 / 4) * ((31416 / 10000 : ℝ) ^ 2 / (2 * x_lo)) + t / 2) := Real.exp_le_exp.mpr hx_tan
        _ = Real.exp ((9 / 4) * ((31416 / 10000 : ℝ) ^ 2 / (2 * x_lo))) * Real.exp (t / 2) := Real.exp_add _ _
        _ ≤ exp94_ub * Real.exp (t / 2) := mul_le_mul_of_nonneg_right hexp94 (Real.exp_nonneg _)
    have hW_le := W_ap_upper_tail M (by omega) v hv0
    have hBv_ge : (3 / 2) * c * π ≤ 2 * π * (M : ℝ) * v := by
      have hcx : c * x = 2 * π * (M : ℝ) := by dsimp only [c, B]; field_simp [hx0.ne']
      have hxv : 3 * π / 2 ≤ x * v := by linarith [(div_lt_iff₀ (show 0 < 2 * x by positivity)).mp hv_gt]
      have := mul_le_mul_of_nonneg_left hxv hc0.le
      calc (3 / 2) * c * π = c * (3 * π / 2) := by ring
        _ ≤ c * (x * v) := this
        _ = (c * x) * v := by ring
        _ = 2 * π * (M : ℝ) * v := by rw [hcx]
    have hden_ge : (1 - e2_ub) ^ 2 ≤ (1 - Real.exp (-2 * π * (M : ℝ) * v)) ^ 2 :=
      pow_le_pow_left₀ h1e_pos.le (by linarith [Real.exp_le_exp.mpr (show -2 * π * (M : ℝ) * v ≤ -(3 / 2) * c * π by linarith)]) 2
    have hW2 : W_ap M v ≤ Real.exp (-2 * π * (M : ℝ) * v) * (2 * π * v) / (1 - e2_ub) ^ 2 := by
      have h1pv : 2 * π * v / (1 + π * v) ≤ 2 * π * v := div_le_self (by positivity) (by nlinarith [Real.pi_pos, hv0])
      have hnum := mul_le_mul_of_nonneg_left h1pv (Real.exp_nonneg (-2 * π * (M : ℝ) * v))
      exact hW_le.trans (div_le_div₀ (by positivity) hnum (sq_pos_of_pos h1e_pos) hden_ge)
    have hprod := mul_le_mul hR_le hW2 (W_ap_nonneg M (by omega) v hv0) (mul_nonneg ((Real.exp_nonneg _).trans hexp94) (Real.exp_nonneg _))
    refine hprod.trans_eq ?_
    have hBv_eq : -2 * π * (M : ℝ) * v = -(3 / 2) * c * π + (-c * t) := by
      have hcx : c * x = 2 * π * (M : ℝ) := by dsimp only [c, B]; field_simp [hx0.ne']
      dsimp only [t]; linear_combination v * hcx
    have hexp_eq : Real.exp (t / 2) * Real.exp (-2 * π * (M : ℝ) * v) =
        Real.exp (-(3 / 2) * c * π) * Real.exp (-(c - 1 / 2) * t) := by
      rw [hBv_eq, Real.exp_add, ← mul_assoc, mul_comm (Real.exp (t / 2)), mul_assoc, ← Real.exp_add]
      congr 2; ring
    have h2piv : 2 * π * v = h * (x * v) := by dsimp only [h]; field_simp [hx0.ne']
    calc
      exp94_ub * Real.exp (t / 2) * (Real.exp (-2 * π * (M : ℝ) * v) * (2 * π * v) / (1 - e2_ub) ^ 2)
        = (1 / (1 - e2_ub) ^ 2) * exp94_ub * (Real.exp (t / 2) * Real.exp (-2 * π * (M : ℝ) * v)) * (2 * π * v) := by ring
      _ = (1 / (1 - e2_ub) ^ 2) * exp94_ub * (Real.exp (-(3 / 2) * c * π) * Real.exp (-(c - 1 / 2) * t)) * (h * (x * v)) := by
          rw [hexp_eq, h2piv]
      _ = _ := by ring
  have hi_maj : IntegrableOn (fun v => (1 / (1 - e2_ub) ^ 2) * exp94_ub * Real.exp (-(3 / 2) * c * π) * h *
      ((x * v) * Real.exp (-(c - 1 / 2) * (x * v - 3 * π / 2)))) (Ioi (3 * π / (2 * x))) volume := by
    have hlam : 0 < (c - 1 / 2) * x := by nlinarith
    have h1 := (integrableOn_pow_mul_exp_neg_Ioi 1 ((c - 1 / 2) * x) hlam).mono_set
      (fun v (hv : 3 * π / (2 * x) < v) => lt_trans (by positivity) hv)
    refine IntegrableOn.congr_fun (Integrable.const_mul h1 ((1 / (1 - e2_ub) ^ 2) * exp94_ub * Real.exp (-(3 / 2) * c * π) * h * x *
      Real.exp ((c - 1 / 2) * (3 * π / 2)))) ?_ measurableSet_Ioi
    intro v _
    have he : Real.exp ((c - 1 / 2) * (3 * π / 2)) * Real.exp (-((c - 1 / 2) * x) * v) =
        Real.exp (-(c - 1 / 2) * (x * v - 3 * π / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only
    rw [pow_one]
    calc
      _ = (1 / (1 - e2_ub) ^ 2) * exp94_ub * Real.exp (-(3 / 2) * c * π) * h * (x * v) *
            (Real.exp ((c - 1 / 2) * (3 * π / 2)) * Real.exp (-((c - 1 / 2) * x) * v)) := by ring
      _ = _ := by rw [he]; ring
  have hi_lhs : IntegrableOn (fun v => |R v| * W_ap M v) (Ioi (3 * π / (2 * x))) volume := by
    have ha : IntegrableOn (fun v => |R v * W_ap M v|) (Ioi (3 * π / (2 * x))) volume :=
      (hR_int.mono_set (fun v (hv : v ∈ Ioi (3 * π / (2 * x))) => lt_trans (by positivity : (0 : ℝ) < 3 * π / (2 * x)) hv)).abs
    exact IntegrableOn.congr_fun ha (fun v hv => by rw [abs_mul, abs_of_nonneg (W_ap_nonneg M (by omega) v (lt_trans (by positivity) hv))]) measurableSet_Ioi
  have hint_le := setIntegral_mono_on hi_lhs hi_maj measurableSet_Ioi hpw
  have hcov : (x / h) * (∫ v in Ioi (3 * π / (2 * x)),
      (1 / (1 - e2_ub) ^ 2) * exp94_ub * Real.exp (-(3 / 2) * c * π) * h *
        ((x * v) * Real.exp (-(c - 1 / 2) * (x * v - 3 * π / 2)))) =
      (1 / (1 - e2_ub) ^ 2) * exp94_ub * Real.exp (-(3 / 2) * c * π) *
        ((3 * π / 2) / (c - 1 / 2) + 1 / (c - 1 / 2) ^ 2) := by
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi (fun u => u * Real.exp (-(c - 1 / 2) * (u - 3 * π / 2))) (3 * π / (2 * x)) hx0]
    simp only [show x * (3 * π / (2 * x)) = 3 * π / 2 by field_simp [hx0.ne'], smul_eq_mul]
    rw [integral_Ioi_shift]
    have hcon : (fun t : ℝ => (3 * π / 2 + t) * Real.exp (-(c - 1 / 2) * (3 * π / 2 + t - 3 * π / 2))) =
        fun t => (3 * π / 2 + t) * Real.exp (-(c - 1 / 2) * t) := by funext t; congr 2; ring
    rw [hcon, integral_shifted_u1_Ioi (3 * π / 2) (c - 1 / 2) (by linarith)]
    set E := Real.exp (-(3 / 2) * c * π)
    set P := (3 * π / 2) / (c - 1 / 2) + 1 / (c - 1 / 2) ^ 2
    field_simp [hx0.ne', hh0.ne']
  have hstep1 := (mul_le_mul_of_nonneg_left hint_le (show 0 ≤ x / h by positivity)).trans_eq hcov
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (show 0 ≤ c ^ 3 by positivity)
  refine hstep2.trans ?_
  have hdec : c ^ 3 * Real.exp (-(3 / 2) * c * π) ≤ c_lo ^ 3 * e2_ub := by
    have ha := pow_mul_exp_neg_antitone 3 (by omega) ((3 / 2) * π) c_lo c (by positivity)
      (by rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith only [Real.pi_gt_d4, hclo_pos]) hc_ge
    have heq1 : -((3 / 2) * π) * c = -(3 / 2) * c * π := by ring
    have heq2 : -((3 / 2) * π) * c_lo = -(3 / 2) * c_lo * π := by ring
    rw [heq1, heq2] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr (by nlinarith only [Real.pi_gt_d4, hclo_pos])).trans he2_ub) (by positivity))
  have hc2_lo : 0 < c_lo - 1 / 2 := by linarith
  have hc2 : 0 < c - 1 / 2 := by linarith
  have hlin_le : (3 * π / 2) / (c - 1 / 2) + 1 / (c - 1 / 2) ^ 2 ≤
      (3 / 2) * (31416 / 10000 : ℝ) / (c_lo - 1 / 2) + 1 / (c_lo - 1 / 2) ^ 2 := by
    have ha : (3 * π / 2) / (c - 1 / 2) ≤ (3 / 2) * (31416 / 10000 : ℝ) / (c_lo - 1 / 2) :=
      div_le_div₀ (by positivity) (by linarith [Real.pi_lt_d4]) hc2_lo (by linarith)
    have hb : 1 / (c - 1 / 2) ^ 2 ≤ 1 / (c_lo - 1 / 2) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hc2_lo) (pow_le_pow_left₀ hc2_lo.le (by linarith) 2)
    linarith
  have hrew : c ^ 3 * ((1 / (1 - e2_ub) ^ 2) * exp94_ub * Real.exp (-(3 / 2) * c * π) *
      ((3 * π / 2) / (c - 1 / 2) + 1 / (c - 1 / 2) ^ 2)) =
      ((1 / (1 - e2_ub) ^ 2) * exp94_ub) * (c ^ 3 * Real.exp (-(3 / 2) * c * π)) *
        ((3 * π / 2) / (c - 1 / 2) + 1 / (c - 1 / 2) ^ 2) := by ring
  rw [hrew]
  calc
    _ ≤ ((1 / (1 - e2_ub) ^ 2) * exp94_ub) * (c_lo ^ 3 * e2_ub) *
        ((3 / 2) * (31416 / 10000 : ℝ) / (c_lo - 1 / 2) + 1 / (c_lo - 1 / 2) ^ 2) := by
        have : 0 ≤ exp94_ub := (Real.exp_nonneg _).trans hexp94
        have : 0 ≤ c ^ 3 * Real.exp (-(3 / 2) * c * π) := by positivity
        have : 0 ≤ (3 * π / 2) / (c - 1 / 2) + 1 / (c - 1 / 2) ^ 2 := by positivity
        have : 0 ≤ c_lo ^ 3 * e2_ub := mul_nonneg (by positivity) ((Real.exp_nonneg _).trans he2_ub)
        gcongr
    _ = _ := by ring

lemma T0_antitone_case (M : ℕ) (hM : 4 ≤ M) (x : ℝ) (hx45 : 9 / 2 ≤ x) (_hxM : x ≤ 4 * (M : ℝ))
    (c_lo x_lo C_iv0 e1_ub e2_ub exp94_ub : ℝ)
    (hclo_pos : 157 / 100 ≤ c_lo) (hclo : c_lo ≤ 2 * π * (M : ℝ) / x) (hxlo : x_lo ≤ x) (hxlo_pos : 9 / 2 ≤ x_lo)
    (he1_ub : Real.exp (-(c_lo * (31415 / 10000 : ℝ))) ≤ e1_ub) (he1_lt : e1_ub < 1)
    (he2_ub : Real.exp (-((3 / 2 : ℝ) * c_lo * (31415 / 10000 : ℝ))) ≤ e2_ub) (he2_lt : e2_ub < 1)
    (hexp94 : Real.exp (9 / 4 * ((31416 / 10000 : ℝ) ^ 2 / (2 * x_lo))) ≤ exp94_ub)
    (hiv0 : (2 * π * (M : ℝ) / x) ^ 3 * ((x / (2 * π / x)) * ∫ v in Ioi (0 : ℝ),
      |(((v : ℂ) * Complex.I) ^ (x : ℂ)).im| * W_ap M v) ≤ C_iv0)
    (hcert : c_lo ^ 3 * (1 / (1 - e1_ub) ^ 2) * e1_ub * ((31416 / 10000 : ℝ) / ((27 / 32) * c_lo) + 1 / ((27 / 32) * c_lo) ^ 2) +
        c_lo ^ 3 * (1 / (1 - e2_ub) ^ 2) * exp94_ub * e2_ub * ((3 / 2) * (31416 / 10000 : ℝ) / (c_lo - 1 / 2) + 1 / (c_lo - 1 / 2) ^ 2) +
        C_iv0 ≤ (4 / 5 : ℝ) * (8 / 9) ^ 3 * 2 / (1 + 1 / c_lo ^ 2) ^ 2) :
    trapezoidal_integral (fun t : ℝ => t ^ x) (M + 1) 0 1 ≤
      trapezoidal_integral (fun t : ℝ => t ^ x) M 0 1 := by
  have hdiff := abel_plana_diff_f0 M (by omega) x (by linarith)
  suffices hge : 0 ≤ ∫ v in Ioi (0 : ℝ),
      ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) - ((v : ℂ) * Complex.I) ^ (x : ℂ)).im * W_ap M v by
    linarith
  let B : ℝ := 2 * π * (M : ℝ)
  let c : ℝ := B / x
  let h : ℝ := 2 * π / x
  let R : ℝ → ℝ := fun v => ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ)).im
  let L : ℝ → ℝ := fun v => (((v : ℂ) * Complex.I) ^ (x : ℂ)).im
  have hx0 : 0 < x := by linarith
  have hB : 0 < B := by dsimp only [B]; positivity
  have hc0 : 0 < c := div_pos hB hx0
  have hh0 : 0 < h := by dsimp only [h]; positivity
  let K : ℕ := Nat.ceil x + 1
  have hR_cont : ContinuousOn R (Ioi 0) := (continuous_im_fc0_one_add_mul_I x (by linarith)).continuousOn
  have hL_cont : ContinuousOn L (Ioi 0) := continuousOn_im_fc0_mul_I x
  have hR_int : IntegrableOn (fun v => R v * W_ap M v) (Ioi 0) volume := by
    refine integrableOn_mul_W_ap M (by omega) R hR_cont ⟨2 ^ (x / 2) * x + 2 ^ K, by positivity, K, by omega, fun v hv => ?_⟩
    by_cases hv1 : v ≤ 1
    · dsimp only [R]; rw [im_fc0_one_add_mul_I, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hb : (1 + v ^ 2) ^ (x / 2) ≤ 2 ^ (x / 2) := Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
      have hs : |Real.sin (x * Real.arctan v)| ≤ x * v := by
        have ha := Real.abs_sin_le_abs (x := x * Real.arctan v)
        rw [abs_of_nonneg (mul_nonneg hx0.le (Real.arctan_nonneg.mpr hv.le))] at ha
        exact ha.trans (mul_le_mul_of_nonneg_left (arctan_bounds v hv.le).2 hx0.le)
      have h1 := mul_le_mul hb hs (abs_nonneg _) (by positivity)
      have hvK : 0 ≤ v ^ K := pow_nonneg hv.le K
      have h2x : 0 ≤ 2 ^ (x / 2) * x := by positivity
      have h2K : 0 ≤ (2 : ℝ) ^ K := by positivity
      nlinarith only [h1, hv, hvK, h2x, h2K]
    · have hv1' : 1 ≤ v := le_of_not_ge hv1
      dsimp only [R]
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [Complex.norm_cpow_real, norm_one_add_mul_I]
      have hsq : Real.sqrt (1 + v ^ 2) ≤ 2 * v := by rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
      have hxK : x ≤ (K : ℝ) := by have := Nat.le_ceil x; dsimp only [K]; push_cast; linarith
      have h1 : (Real.sqrt (1 + v ^ 2)) ^ x ≤ 2 ^ K * v ^ K := by
        calc
          (Real.sqrt (1 + v ^ 2)) ^ x ≤ (2 * v) ^ x := Real.rpow_le_rpow (Real.sqrt_nonneg _) hsq (by linarith)
          _ ≤ (2 * v) ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hxK
          _ = 2 ^ K * v ^ K := by rw [Real.rpow_natCast, mul_pow]
      have hvK : 0 ≤ v ^ K := pow_nonneg hv.le K
      have hpos1 : 0 ≤ 2 ^ (x / 2) * x := by positivity
      have hpos2 : 0 ≤ (2 : ℝ) ^ K := by positivity
      nlinarith only [h1, hv, hvK, hpos1, hpos2]
  have hL_int : IntegrableOn (fun v => L v * W_ap M v) (Ioi 0) volume := by
    refine integrableOn_mul_W_ap M (by omega) L hL_cont ⟨1, by norm_num, K, by omega, fun v hv => ?_⟩
    dsimp only [L]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_fc0_mul_I x v hv, one_mul]
    by_cases hv1 : v ≤ 1
    · have : v ^ x ≤ v := by
        calc v ^ x ≤ v ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hv hv1 (by linarith)
          _ = v := Real.rpow_one v
      linarith [pow_nonneg hv.le K]
    · have hv1' : 1 ≤ v := le_of_not_ge hv1
      have hxK : x ≤ (K : ℝ) := by have := Nat.le_ceil x; dsimp only [K]; push_cast; linarith
      have : v ^ x ≤ v ^ K := by simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hv1' hxK
      linarith
  have hcongr : (∫ v in Ioi (0 : ℝ), ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) - ((v : ℂ) * Complex.I) ^ (x : ℂ)).im * W_ap M v) =
      ∫ v in Ioi (0 : ℝ), (R v - L v) * W_ap M v := rfl
  rw [hcongr]
  apply ap_split_nonneg_of_tail_bounds M (by omega) x hx0 R L hR_int hL_int
  suffices hscaled : c ^ 3 * ((x / h) * ∫ v in Ioc (π / x) (3 * π / (2 * x)), |R v| * W_ap M v) +
      c ^ 3 * ((x / h) * ∫ v in Ioi (3 * π / (2 * x)), |R v| * W_ap M v) +
      c ^ 3 * ((x / h) * ∫ v in Ioi (0 : ℝ), |L v| * W_ap M v) ≤
      c ^ 3 * ((x / h) * ∫ v in (0 : ℝ)..(π / x), R v * W_ap M v) by
    have hpos : 0 < c ^ 3 * (x / h) := by positivity
    exact (mul_le_mul_iff_right₀ hpos).mp (by linarith only [hscaled])
  have hP0 := T0_principal_lower M hM x c_lo hx45 hclo_pos hclo hR_int
  have hT0a := T0_tailA_bound M hM x c_lo e1_ub hx45 hclo_pos hclo he1_ub he1_lt hR_int
  have hT0b := T0_tailB_bound M hM x c_lo x_lo e2_ub exp94_ub hx45 hclo_pos hclo hxlo hxlo_pos he2_ub he2_lt hexp94 hR_int
  dsimp only at hP0 hT0a hT0b
  exact (add_le_add (add_le_add hT0a hT0b) hiv0).trans (hcert.trans hP0)


lemma T0_antitone_ap (M : ℕ) (hM : 4 ≤ M) (x : ℝ) (hx45 : 9 / 2 ≤ x) (hxM : x ≤ 4 * (M : ℝ)) :
    trapezoidal_integral (fun t : ℝ => t ^ x) (M + 1) 0 1 ≤
      trapezoidal_integral (fun t : ℝ => t ^ x) M 0 1 := by
  have hx0 : 0 < x := by linarith
  have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
  by_cases hx8 : 8 ≤ x
  · refine T0_antitone_case M hM x hx45 hxM (15707 / 10000 : ℝ) (8 : ℝ) (1 / 1000 : ℝ) (7197 / 1000000 : ℝ) (611 / 1000000 : ℝ) (4007 / 1000 : ℝ)
      (by norm_num) (by rw [le_div_iff₀ hx0]; nlinarith [Real.pi_gt_d4]) hx8 (by norm_num)
      (le_trans (exp_neg_bounds_scaled ((15707 / 10000 : ℝ) * (31415 / 10000 : ℝ)) 10 (by decide) (by norm_num) (by norm_num)).2 (by norm_num))
      (by norm_num)
      (le_trans (exp_neg_bounds_scaled ((3 / 2 : ℝ) * (15707 / 10000 : ℝ) * (31415 / 10000 : ℝ)) 15 (by decide) (by norm_num) (by norm_num)).2 (by norm_num))
      (by norm_num)
      (le_trans (exp_pos_le_scaled (9 / 4 * ((31416 / 10000 : ℝ) ^ 2 / (2 * (8 : ℝ)))) 3 (by decide) (by norm_num) (by norm_num)) (by norm_num))
      (iv0_c3_x8 M hM x hx8 hxM) (by norm_num)
  · refine T0_antitone_case M hM x hx45 hxM (5 / 2 : ℝ) (9 / 2 : ℝ) (1 / 500 : ℝ) (389 / 1000000 : ℝ) (1 / 125000 : ℝ) (11793 / 1000 : ℝ)
      (by norm_num) (by have hx8' : x ≤ 8 := le_of_not_ge hx8; rw [le_div_iff₀ hx0]; nlinarith [Real.pi_gt_d4]) hx45 (by norm_num)
      (le_trans (exp_neg_bounds_scaled ((5 / 2 : ℝ) * (31415 / 10000 : ℝ)) 16 (by decide) (by norm_num) (by norm_num)).2 (by norm_num))
      (by norm_num)
      (le_trans (exp_neg_bounds_scaled ((3 / 2 : ℝ) * (5 / 2 : ℝ) * (31415 / 10000 : ℝ)) 24 (by decide) (by norm_num) (by norm_num)).2 (by norm_num))
      (by norm_num)
      (le_trans (exp_pos_le_scaled (9 / 4 * ((31416 / 10000 : ℝ) ^ 2 / (2 * (9 / 2 : ℝ)))) 5 (by decide) (by norm_num) (by norm_num)) (by norm_num))
      (iv0_c3_x45 M hM x hx45 hxM) (by norm_num)

/-! ### `T_2` monotonicity via Abel-Plana (`M >= 4`, `9/2 <= x <= 4*M`) -/

lemma J3_antitone (a b : ℝ) (hab : a ≤ b) :
    (∫ u in (0 : ℝ)..π, u ^ 3 * Real.sin u * Real.exp (-b * u)) ≤
    (∫ u in (0 : ℝ)..π, u ^ 3 * Real.sin u * Real.exp (-a * u)) := by
  refine intervalIntegral.integral_mono_on Real.pi_pos.le
    ((by fun_prop : Continuous _).intervalIntegrable 0 π)
    ((by fun_prop : Continuous _).intervalIntegrable 0 π) ?_
  intro u hu
  have h1 : 0 ≤ u ^ 3 * Real.sin u := mul_nonneg (pow_nonneg hu.1 3) (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hu.1])) h1

lemma J3_lower_rat (c_hi e_lo : ℝ) (hc : 1 ≤ c_hi) (he_lo : e_lo ≤ Real.exp (-(c_hi * (31416 / 10000 : ℝ)))) :
    24 * c_hi * (c_hi ^ 2 - 1) / (c_hi ^ 2 + 1) ^ 4 * (1 + e_lo) +
    ((31415 / 10000 : ℝ) ^ 3 / (c_hi ^ 2 + 1) + 6 * (31415 / 10000 : ℝ) ^ 2 * c_hi / (c_hi ^ 2 + 1) ^ 2 +
      6 * (31415 / 10000 : ℝ) * (3 * c_hi ^ 2 - 1) / (c_hi ^ 2 + 1) ^ 3) * e_lo ≤
    ∫ u in (0 : ℝ)..π, u ^ 3 * Real.sin u * Real.exp (-c_hi * u) := by
  rw [integral_J3 c_hi (by linarith)]
  have he : e_lo ≤ Real.exp (-c_hi * π) :=
    he_lo.trans (Real.exp_le_exp.mpr (by nlinarith [Real.pi_lt_d4]))
  have hpi : (31415 / 10000 : ℝ) ≤ π := by linarith [Real.pi_gt_d4]
  have h1 : 0 ≤ 24 * c_hi * (c_hi ^ 2 - 1) / (c_hi ^ 2 + 1) ^ 4 := by
    have : 0 ≤ c_hi ^ 2 - 1 := by nlinarith
    positivity
  have h2 : 0 ≤ (31415 / 10000 : ℝ) ^ 3 / (c_hi ^ 2 + 1) + 6 * (31415 / 10000 : ℝ) ^ 2 * c_hi / (c_hi ^ 2 + 1) ^ 2 +
      6 * (31415 / 10000 : ℝ) * (3 * c_hi ^ 2 - 1) / (c_hi ^ 2 + 1) ^ 3 := by
    have : 0 ≤ 3 * c_hi ^ 2 - 1 := by nlinarith
    positivity
  have h3 : (31415 / 10000 : ℝ) ^ 3 / (c_hi ^ 2 + 1) + 6 * (31415 / 10000 : ℝ) ^ 2 * c_hi / (c_hi ^ 2 + 1) ^ 2 +
      6 * (31415 / 10000 : ℝ) * (3 * c_hi ^ 2 - 1) / (c_hi ^ 2 + 1) ^ 3 ≤
      π ^ 3 / (c_hi ^ 2 + 1) + 6 * π ^ 2 * c_hi / (c_hi ^ 2 + 1) ^ 2 +
      6 * π * (3 * c_hi ^ 2 - 1) / (c_hi ^ 2 + 1) ^ 3 := by
    have : 0 ≤ 3 * c_hi ^ 2 - 1 := by nlinarith
    gcongr
  have ha : 24 * c_hi * (c_hi ^ 2 - 1) / (c_hi ^ 2 + 1) ^ 4 * (1 + e_lo) ≤
      24 * c_hi * (c_hi ^ 2 - 1) / (c_hi ^ 2 + 1) ^ 4 * (1 + Real.exp (-c_hi * π)) :=
    mul_le_mul_of_nonneg_left (by linarith) h1
  have hb : ((31415 / 10000 : ℝ) ^ 3 / (c_hi ^ 2 + 1) + 6 * (31415 / 10000 : ℝ) ^ 2 * c_hi / (c_hi ^ 2 + 1) ^ 2 +
        6 * (31415 / 10000 : ℝ) * (3 * c_hi ^ 2 - 1) / (c_hi ^ 2 + 1) ^ 3) * e_lo ≤
      (π ^ 3 / (c_hi ^ 2 + 1) + 6 * π ^ 2 * c_hi / (c_hi ^ 2 + 1) ^ 2 +
        6 * π * (3 * c_hi ^ 2 - 1) / (c_hi ^ 2 + 1) ^ 3) * Real.exp (-c_hi * π) := by
    calc
      _ ≤ ((31415 / 10000 : ℝ) ^ 3 / (c_hi ^ 2 + 1) + 6 * (31415 / 10000 : ℝ) ^ 2 * c_hi / (c_hi ^ 2 + 1) ^ 2 +
            6 * (31415 / 10000 : ℝ) * (3 * c_hi ^ 2 - 1) / (c_hi ^ 2 + 1) ^ 3) * Real.exp (-c_hi * π) :=
            mul_le_mul_of_nonneg_left he h2
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
  linarith

lemma R2_mul_W_ap_integrableOn (M : ℕ) (hM : 0 < M) (x : ℝ) (hx : 4 ≤ x) :
    IntegrableOn (fun v : ℝ =>
      -((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2).im * W_ap M v)
      (Ioi 0) volume := by
  let R2 : ℝ → ℝ := fun v => -((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2).im
  have hR2_cont : ContinuousOn R2 (Ioi 0) :=
    (continuous_neg.comp (continuous_im_fc2_one_add_mul_I x (by linarith))).continuousOn
  let K : ℕ := Nat.ceil x + 2
  refine integrableOn_mul_W_ap M hM R2 hR2_cont ⟨2 ^ (x / 2) + 2 ^ K, by positivity, K, by omega, fun v hv => ?_⟩
  dsimp only [R2]; rw [abs_neg]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, norm_pow, Complex.norm_cpow_real, norm_one_add_mul_I, clog_one_add_mul_I,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, add_zero, zero_add, mul_one]
  have hlogsq : (1 / 2 * Real.log (1 + v ^ 2)) * (1 / 2 * Real.log (1 + v ^ 2)) + Real.arctan v * Real.arctan v ≤ v ^ 2 := by
    simpa [sq] using norm_clog_one_add_mul_I_sq_le v hv.le
  by_cases hv1 : v ≤ 1
  · have hbase : Real.sqrt (1 + v ^ 2) ^ x ≤ 2 ^ (x / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * x = x / 2 by ring]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
    have hv2 : v ^ 2 ≤ v := by nlinarith
    have h1 := (mul_le_mul hbase hlogsq (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by positivity)).trans (mul_le_mul_of_nonneg_left hv2 (by positivity))
    have hvK : 0 ≤ v ^ K := pow_nonneg hv.le K
    have h2K : 0 ≤ (2 : ℝ) ^ K := by positivity
    have h2x : 0 ≤ (2 : ℝ) ^ (x / 2) := by positivity
    nlinarith only [h1, hvK, h2K, h2x, hv]
  · have hv1' : 1 ≤ v := le_of_not_ge hv1
    have hsq : Real.sqrt (1 + v ^ 2) ≤ 2 * v := by rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
    have hxK : x + 2 ≤ (K : ℝ) := by have := Nat.le_ceil x; dsimp only [K]; push_cast; linarith
    have h1 : Real.sqrt (1 + v ^ 2) ^ x * v ^ 2 ≤ 2 ^ K * v ^ K := by
      have ha : Real.sqrt (1 + v ^ 2) ^ x ≤ (2 * v) ^ x :=
        Real.rpow_le_rpow (Real.sqrt_nonneg _) hsq (by linarith)
      have hb : (2 * v) ^ x * v ^ 2 ≤ (2 * v) ^ (K : ℝ) := by
        have h2v : (2 * v) ^ x * v ^ 2 ≤ (2 * v) ^ x * (2 * v) ^ (2 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith) _)
          have h2e : (2 * v) ^ (2 : ℝ) = (2 * v) ^ (2 : ℕ) := Real.rpow_natCast (2 * v) 2
          rw [h2e, mul_pow]
          linarith only [sq_nonneg v]
        rw [← Real.rpow_add (by linarith)] at h2v
        exact h2v.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hxK)
      calc
        Real.sqrt (1 + v ^ 2) ^ x * v ^ 2 ≤ (2 * v) ^ x * v ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg v)
        _ ≤ (2 * v) ^ (K : ℝ) := hb
        _ = 2 ^ K * v ^ K := by rw [Real.rpow_natCast, mul_pow]
    have h2 := (mul_le_mul_of_nonneg_left hlogsq (Real.rpow_nonneg (Real.sqrt_nonneg _) _)).trans h1
    have hvK : 0 ≤ v ^ K := pow_nonneg hv.le K
    have hpos : 0 ≤ (2 : ℝ) ^ (x / 2) := by positivity
    have h2K : 0 ≤ (2 : ℝ) ^ K := by positivity
    nlinarith only [h2, hvK, hpos, h2K, hv]

lemma T2_ap_reduction (M : ℕ) (hM : 4 ≤ M) (x : ℝ) (hx45 : 9 / 2 ≤ x)
    (hmain :
      let R2 : ℝ → ℝ := fun v => -((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2).im
      let L2 : ℝ → ℝ := fun v => -(((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im
      let h : ℝ := 2 * π / x
      (x ^ 3 / h) * (∫ v in Ioc (π / x) (3 * π / (2 * x)), |R2 v| * W_ap M v) +
      (x ^ 3 / h) * (∫ v in Ioi (3 * π / (2 * x)), |R2 v| * W_ap M v) +
      (x ^ 3 / h) * (∫ v in Ioi (0 : ℝ), |L2 v| * W_ap M v) ≤
      (x ^ 3 / h) * (∫ v in (0 : ℝ)..(π / x), R2 v * W_ap M v)) :
    trapezoidal_integral (fun t : ℝ => t ^ x * Real.log t ^ 2) M 0 1 ≤
      trapezoidal_integral (fun t : ℝ => t ^ x * Real.log t ^ 2) (M + 1) 0 1 := by
  have hdiff := abel_plana_diff_f2 M (by omega) x (by linarith)
  let R2 : ℝ → ℝ := fun v => -((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2).im
  let L2 : ℝ → ℝ := fun v => -(((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < 2 * π / x := by positivity
  have hR2_int : IntegrableOn (fun v => R2 v * W_ap M v) (Ioi 0) volume :=
    R2_mul_W_ap_integrableOn M (by omega) x (by linarith)
  have hL2_cont : ContinuousOn L2 (Ioi 0) :=
    continuous_neg.comp_continuousOn (continuousOn_im_fc2_mul_I x)
  let K : ℕ := Nat.ceil x + 1
  have hL2_int : IntegrableOn (fun v => L2 v * W_ap M v) (Ioi 0) volume := by
    refine integrableOn_mul_W_ap M (by omega) L2 hL2_cont
      ⟨2 + (π / 2) ^ 2 + 2 + (π / 2) ^ 2, by positivity, K, by omega, fun v hv => ?_⟩
    dsimp only [L2]; rw [abs_neg]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_fc2_mul_I x v hv]
    have hlsq := log_sq_le_inv_add v hv
    by_cases hv1 : v ≤ 1
    · have hvx1 : v ^ (x - 1) ≤ v := (Real.rpow_le_rpow_of_exponent_ge hv hv1 (by linarith)).trans_eq (Real.rpow_one v)
      have hvx : v ^ x ≤ v := (Real.rpow_le_rpow_of_exponent_ge hv hv1 (by linarith)).trans_eq (Real.rpow_one v)
      have hprod : v ^ x * Real.log v ^ 2 ≤ 2 * v := by
        have ha : v ^ x * v⁻¹ = v ^ (x - 1) := by rw [Real.rpow_sub hv, Real.rpow_one, div_eq_mul_inv]
        have hb : v ^ x * v ≤ v := by nlinarith [hvx, hv]
        have hm := mul_le_mul_of_nonneg_left hlsq (Real.rpow_nonneg hv.le x)
        have h1 : v ^ x * ((11 / 20 : ℝ) * (v⁻¹ + v)) = 11 / 20 * (v ^ x * v⁻¹) + 11 / 20 * (v ^ x * v) := by ring
        rw [h1, ha] at hm
        linarith only [hm, hb, hvx1, hv]
      have hvK : 0 ≤ v ^ K := pow_nonneg hv.le K
      have hpi2 : 0 ≤ (π / 2) ^ 2 := sq_nonneg (π / 2)
      nlinarith only [hprod, hvx, hv, hvK, hpi2]
    · have hv1' : 1 ≤ v := le_of_not_ge hv1
      have hxK : x + 1 ≤ (K : ℝ) := by have := Nat.le_ceil x; dsimp only [K]; push_cast; linarith
      have hvx1 : v ^ (x - 1) ≤ v ^ K := by
        simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hv1' (by linarith : x - 1 ≤ (K : ℝ))
      have hvx : v ^ x ≤ v ^ K := by
        simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hv1' (by linarith : x ≤ (K : ℝ))
      have hvxp1 : v ^ (x + 1) ≤ v ^ K := by
        simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hv1' hxK
      have hvK : 0 ≤ v ^ K := pow_nonneg hv.le K
      have hprod : v ^ x * Real.log v ^ 2 ≤ 2 * v ^ K := by
        have ha : v ^ x * v⁻¹ = v ^ (x - 1) := by rw [Real.rpow_sub hv, Real.rpow_one, div_eq_mul_inv]
        have hb : v ^ x * v = v ^ (x + 1) := by rw [Real.rpow_add hv, Real.rpow_one]
        have hm := mul_le_mul_of_nonneg_left hlsq (Real.rpow_nonneg hv.le x)
        have h1 : v ^ x * ((11 / 20 : ℝ) * (v⁻¹ + v)) = 11 / 20 * (v ^ x * v⁻¹) + 11 / 20 * (v ^ x * v) := by ring
        rw [h1, ha, hb] at hm
        linarith only [hm, hvx1, hvxp1, hvK]
      have hpi2 : 0 ≤ (π / 2) ^ 2 := sq_nonneg (π / 2)
      nlinarith only [hprod, hvx, hv, hvK, hpi2]
  have hbd : (∫ v in Ioc (π / x) (3 * π / (2 * x)), |R2 v| * W_ap M v) +
      (∫ v in Ioi (3 * π / (2 * x)), |R2 v| * W_ap M v) +
      (∫ v in Ioi (0 : ℝ), |L2 v| * W_ap M v) ≤
      ∫ v in (0 : ℝ)..(π / x), R2 v * W_ap M v := by
    have hpos : 0 < x ^ 3 / (2 * π / x) := by positivity
    dsimp only at hmain
    exact (mul_le_mul_iff_right₀ hpos).mp (by rw [mul_add, mul_add]; exact hmain)
  have hge := ap_split_nonneg_of_tail_bounds M (by omega) x hx0 R2 L2 hR2_int hL2_int hbd
  have hneg : -(∫ v in Ioi (0 : ℝ),
      ((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2 -
        ((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im * W_ap M v) =
      ∫ v in Ioi (0 : ℝ), (R2 v - L2 v) * W_ap M v := by
    rw [← MeasureTheory.integral_neg]
    congr 1; funext v; simp [R2, L2]; ring
  linarith

lemma T2_tailA_bound (M : ℕ) (hM : 4 ≤ M) (x : ℝ) (hx45 : 9 / 2 ≤ x) (_hxM : x ≤ 4 * (M : ℝ))
    (e1_ub lam_lo : ℝ) (he1 : Real.exp (-(2 * π * (M : ℝ) / x) * π) ≤ e1_ub) (he1_lt : e1_ub < 1)
    (_hlam0 : 0 < lam_lo) (hlam : lam_lo ≤ (27 / 32) * (2 * π * (M : ℝ) / x)) :
    let R2 : ℝ → ℝ := fun v => -((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2).im
    let c : ℝ := 2 * π * (M : ℝ) / x
    let h : ℝ := 2 * π / x
    (x ^ 3 / h) * (∫ v in Ioc (π / x) (3 * π / (2 * x)), |R2 v| * W_ap M v) ≤
      (1 / (1 - e1_ub) ^ 2) * Real.exp (-c * π) *
        ∫ t in (0 : ℝ)..(π / 2), (π + t) ^ 3 * Real.exp (-lam_lo * t) := by
  dsimp only
  let R2 : ℝ → ℝ := fun v => -((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2).im
  let B : ℝ := 2 * π * (M : ℝ)
  let c : ℝ := B / x
  let h : ℝ := 2 * π / x
  have hx0 : 0 < x := by linarith
  have hB : 0 < B := by dsimp only [B]; positivity
  have hc0 : 0 < c := div_pos hB hx0
  have hh0 : 0 < h := by dsimp only [h]; positivity
  have hh_le : h ≤ c / 4 := by
    dsimp only [h, c, B]
    have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
    rw [div_div, div_le_div_iff₀ hx0 (by positivity)]
    have h2px : 0 < 2 * π * x := by positivity
    have h1 : 2 * π * (x * 4) = 4 * (2 * π * x) := by ring
    have h2 : 2 * π * (M : ℝ) * x = (M : ℝ) * (2 * π * x) := by ring
    nlinarith only [h1, h2, h2px, hM4]
  have h1e_pos : 0 < 1 - e1_ub := by linarith
  have hp1 : 0 ≤ π / x := by positivity
  have hp2 : π / x ≤ 3 * π / (2 * x) := by
    have : 0 < π / x := by positivity
    have : 3 * π / (2 * x) = (3 / 2 : ℝ) * (π / x) := by ring
    linarith
  have hpw : ∀ v ∈ Ioc (π / x) (3 * π / (2 * x)),
      |R2 v| * W_ap M v ≤
      (1 / (1 - e1_ub) ^ 2) * Real.exp (-c * π) * (h / x ^ 2) *
        ((x * v) ^ 3 * Real.exp (-lam_lo * (x * v - π))) := by
    intro v hv
    have hv0 : 0 < v := hp1.trans_lt hv.1
    let t : ℝ := x * v - π
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith [(div_lt_iff₀ hx0).mp hv.1]
    have ht_hi : t ≤ π / 2 := by
      dsimp only [t]; linarith [(le_div_iff₀ (show 0 < 2 * x by positivity)).mp hv.2]
    have hR2_le : |R2 v| ≤ Real.exp (π ^ 2 / (2 * x) + (5 / 8) * h * t) * v ^ 2 := by
      dsimp only [R2]; rw [abs_neg]
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, norm_pow, Complex.norm_cpow_real, norm_one_add_mul_I, clog_one_add_mul_I,
        Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, zero_add, mul_one]
      have hlogsq : (1 / 2 * Real.log (1 + v ^ 2)) * (1 / 2 * Real.log (1 + v ^ 2)) + Real.arctan v * Real.arctan v ≤ v ^ 2 := by
        simpa [sq] using norm_clog_one_add_mul_I_sq_le v hv0.le
      have hbase : Real.sqrt (1 + v ^ 2) ^ x ≤ Real.exp (π ^ 2 / (2 * x) + (5 / 8) * h * t) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * x = x / 2 by ring,
          Real.rpow_def_of_pos (by positivity : 0 < 1 + v ^ 2)]
        apply Real.exp_le_exp.mpr
        have hlog := (log_one_add_bounds (v ^ 2) (sq_nonneg v)).2
        have hxv_eq : x * v = π + t := by dsimp only [t]; ring
        have hsq : (x * v) ^ 2 ≤ π ^ 2 + (5 / 2) * π * t := by rw [hxv_eq]; nlinarith [ht0, ht_hi]
        have h2 : v ^ 2 * (x / 2) = (x * v) ^ 2 / (2 * x) := by field_simp [hx0.ne']
        have h3 : (π ^ 2 + (5 / 2) * π * t) / (2 * x) = π ^ 2 / (2 * x) + (5 / 8) * h * t := by
          dsimp only [h]; field_simp [hx0.ne']; ring
        calc
          Real.log (1 + v ^ 2) * (x / 2) ≤ v ^ 2 * (x / 2) := mul_le_mul_of_nonneg_right hlog (by linarith)
          _ = (x * v) ^ 2 / (2 * x) := h2
          _ ≤ (π ^ 2 + (5 / 2) * π * t) / (2 * x) := div_le_div_of_nonneg_right hsq (by positivity)
          _ = π ^ 2 / (2 * x) + (5 / 8) * h * t := h3
      exact mul_le_mul hbase hlogsq (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Real.exp_nonneg _)
    have hW_le := W_ap_upper_tail M (by omega) v hv0
    have hBv_ge : c * π ≤ 2 * π * (M : ℝ) * v := by
      have hcx : c * x = 2 * π * (M : ℝ) := by dsimp only [c, B]; field_simp [hx0.ne']
      have hxv : π ≤ x * v := by linarith [(div_lt_iff₀ hx0).mp hv.1]
      have := mul_le_mul_of_nonneg_left hxv hc0.le
      calc c * π ≤ c * (x * v) := this
        _ = (c * x) * v := by ring
        _ = 2 * π * (M : ℝ) * v := by rw [hcx]
    have hden_ge : (1 - e1_ub) ^ 2 ≤ (1 - Real.exp (-2 * π * (M : ℝ) * v)) ^ 2 :=
      pow_le_pow_left₀ h1e_pos.le (by linarith [Real.exp_le_exp.mpr (show -2 * π * (M : ℝ) * v ≤ -c * π by linarith)]) 2
    have hW2 : W_ap M v ≤ Real.exp (-2 * π * (M : ℝ) * v) * (2 * π * v / (1 + π * v)) / (1 - e1_ub) ^ 2 :=
      hW_le.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1e_pos) hden_ge)
    have hy_ub : π ^ 2 / (2 * x) ≤ 5 / 4 := by
      have : π ^ 2 ≤ (3.1416 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hdiv_y : Real.exp (π ^ 2 / (2 * x)) / (1 + π * v) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 := exp_le_one_add_two_mul (π ^ 2 / (2 * x)) (by positivity) hy_ub
      have h2 : 2 * (π ^ 2 / (2 * x)) ≤ π * v := by
        have hxv : π ≤ x * v := by linarith [(div_lt_iff₀ hx0).mp hv.1]
        have := mul_le_mul_of_nonneg_left hxv Real.pi_pos.le
        rw [show 2 * (π ^ 2 / (2 * x)) = π ^ 2 / x by ring, div_le_iff₀ hx0]; nlinarith
      linarith
    have hBv_eq : -2 * π * (M : ℝ) * v = -c * π + (-c * t) := by
      have hcx : c * x = 2 * π * (M : ℝ) := by dsimp only [c, B]; field_simp [hx0.ne']
      dsimp only [t]; linear_combination v * hcx
    have hexp_comb : Real.exp (π ^ 2 / (2 * x) + (5 / 8) * h * t) * Real.exp (-2 * π * (M : ℝ) * v) ≤
        Real.exp (π ^ 2 / (2 * x)) * Real.exp (-c * π) * Real.exp (-lam_lo * t) := by
      rw [hBv_eq, ← Real.exp_add]
      have : Real.exp (π ^ 2 / (2 * x)) * Real.exp (-c * π) * Real.exp (-lam_lo * t) =
          Real.exp (π ^ 2 / (2 * x) + (-c * π) + (-lam_lo * t)) := by rw [Real.exp_add, Real.exp_add]
      rw [this]
      exact Real.exp_le_exp.mpr (by nlinarith only [hh_le, hlam, ht0])
    have hv3_eq : v ^ 2 * (2 * π * v) = (h / x ^ 2) * (x * v) ^ 3 := by
      dsimp only [h]; field_simp [hx0.ne']
    have hprod := mul_le_mul hR2_le hW2 (W_ap_nonneg M (by omega) v hv0) (by positivity)
    refine hprod.trans ?_
    calc
      Real.exp (π ^ 2 / (2 * x) + (5 / 8) * h * t) * v ^ 2 *
          (Real.exp (-2 * π * (M : ℝ) * v) * (2 * π * v / (1 + π * v)) / (1 - e1_ub) ^ 2)
        = (Real.exp (π ^ 2 / (2 * x) + (5 / 8) * h * t) * Real.exp (-2 * π * (M : ℝ) * v)) *
            (v ^ 2 * (2 * π * v) / ((1 + π * v) * (1 - e1_ub) ^ 2)) := by simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (Real.exp (π ^ 2 / (2 * x)) * Real.exp (-c * π) * Real.exp (-lam_lo * t)) *
            (v ^ 2 * (2 * π * v) / ((1 + π * v) * (1 - e1_ub) ^ 2)) :=
            mul_le_mul_of_nonneg_right hexp_comb (by positivity)
      _ = (Real.exp (π ^ 2 / (2 * x)) / (1 + π * v)) *
            ((1 / (1 - e1_ub) ^ 2) * Real.exp (-c * π) * (h / x ^ 2) * ((x * v) ^ 3 * Real.exp (-lam_lo * t))) := by
            rw [hv3_eq]; simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ 1 * ((1 / (1 - e1_ub) ^ 2) * Real.exp (-c * π) * (h / x ^ 2) * ((x * v) ^ 3 * Real.exp (-lam_lo * t))) :=
            mul_le_mul_of_nonneg_right hdiv_y (by positivity)
      _ = _ := one_mul _
  have hi_maj : IntegrableOn (fun v => (1 / (1 - e1_ub) ^ 2) * Real.exp (-c * π) * (h / x ^ 2) *
      ((x * v) ^ 3 * Real.exp (-lam_lo * (x * v - π)))) (Ioc (π / x) (3 * π / (2 * x))) volume :=
    (by fun_prop : Continuous _).integrableOn_Ioc
  have hi_lhs : IntegrableOn (fun v => |R2 v| * W_ap M v) (Ioc (π / x) (3 * π / (2 * x))) volume := by
    have hcR2 : ContinuousOn (fun v => |R2 v|) (Ioc (π / x) (3 * π / (2 * x))) :=
      (continuous_abs.comp (continuous_neg.comp (continuous_im_fc2_one_add_mul_I x (by linarith)))).continuousOn
    have hcW : ContinuousOn (W_ap M) (Ioc (π / x) (3 * π / (2 * x))) :=
      (continuousOn_W_ap M (by omega)).mono (fun v hv => hp1.trans_lt hv.1)
    exact hi_maj.mono' ((hcR2.mul hcW).aestronglyMeasurable measurableSet_Ioc)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (W_ap_nonneg M (by omega) v (hp1.trans_lt hv.1)))]
          exact hpw v hv)
  have hint_le := setIntegral_mono_on hi_lhs hi_maj measurableSet_Ioc hpw
  refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
  rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hp2,
    intervalIntegral.integral_comp_mul_left (fun u => u ^ 3 * Real.exp (-lam_lo * (u - π))) hx0.ne']
  simp only [mul_div_cancel₀ _ hx0.ne', show x * (3 * π / (2 * x)) = 3 * π / 2 by field_simp [hx0.ne'], smul_eq_mul]
  have hshift : (∫ u in π..(3 * π / 2), u ^ 3 * Real.exp (-lam_lo * (u - π))) =
      ∫ t in (0 : ℝ)..(π / 2), (π + t) ^ 3 * Real.exp (-lam_lo * t) := by
    have h1 := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := π / 2)
      (fun u => u ^ 3 * Real.exp (-lam_lo * (u - π))) π
    rw [zero_add, show π / 2 + π = 3 * π / 2 by ring] at h1
    rw [← h1]
    apply intervalIntegral.integral_congr; intro t _; ring_nf
  rw [hshift]
  set E := Real.exp (-c * π)
  set I := ∫ t in (0 : ℝ)..(π / 2), (π + t) ^ 3 * Real.exp (-lam_lo * t)
  dsimp only [h]
  field_simp [hx0.ne']

lemma T2_tailB_bound (M : ℕ) (hM : 4 ≤ M) (x : ℝ) (hx45 : 9 / 2 ≤ x) (hxM : x ≤ 4 * (M : ℝ))
    (e2_ub K_t2b : ℝ) (he2 : Real.exp (-(3 / 2) * (2 * π * (M : ℝ) / x) * π) ≤ e2_ub) (he2_lt : e2_ub < 1)
    (hK0 : 0 ≤ K_t2b) (hK : Real.exp (9 / 4 * (π ^ 2 / (2 * x))) ≤ K_t2b * (1 + 3 * (π ^ 2 / (2 * x)))) :
    let R2 : ℝ → ℝ := fun v => -((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2).im
    let c : ℝ := 2 * π * (M : ℝ) / x
    let h : ℝ := 2 * π / x
    (x ^ 3 / h) * (∫ v in Ioi (3 * π / (2 * x)), |R2 v| * W_ap M v) ≤
      (1 / (1 - e2_ub) ^ 2) * K_t2b * Real.exp (-(3 / 2) * c * π) *
        ((3 * π / 2) ^ 3 / (c - 1 / 2) + 3 * (3 * π / 2) ^ 2 / (c - 1 / 2) ^ 2 +
         6 * (3 * π / 2) / (c - 1 / 2) ^ 3 + 6 / (c - 1 / 2) ^ 4) := by
  dsimp only
  let R2 : ℝ → ℝ := fun v => -((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2).im
  let B : ℝ := 2 * π * (M : ℝ)
  let c : ℝ := B / x
  let h : ℝ := 2 * π / x
  have hx0 : 0 < x := by linarith
  have hB : 0 < B := by dsimp only [B]; positivity
  have hc0 : 0 < c := div_pos hB hx0
  have hh0 : 0 < h := by dsimp only [h]; positivity
  have hc_ge : 1 < c := by
    dsimp only [c, B]; rw [lt_div_iff₀ hx0]; nlinarith [Real.pi_gt_d4]
  have h1e_pos : 0 < 1 - e2_ub := by linarith
  have hpw : ∀ v ∈ Ioi (3 * π / (2 * x)),
      |R2 v| * W_ap M v ≤
      (1 / (1 - e2_ub) ^ 2) * K_t2b * Real.exp (-(3 / 2) * c * π) * (h / x ^ 2) *
        ((x * v) ^ 3 * Real.exp (-(c - 1 / 2) * (x * v - 3 * π / 2))) := by
    intro v hv
    have hv_gt : 3 * π / (2 * x) < v := hv
    have hv0 : 0 < v := lt_trans (by positivity) hv_gt
    let v0 : ℝ := 3 * π / (2 * x)
    let t : ℝ := x * v - 3 * π / 2
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith [(div_lt_iff₀ (show 0 < 2 * x by positivity)).mp hv_gt]
    have hR2_le : |R2 v| ≤ Real.exp (9 / 4 * (π ^ 2 / (2 * x))) * Real.exp (t / 2) * v ^ 2 := by
      dsimp only [R2]; rw [abs_neg]
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, norm_pow, Complex.norm_cpow_real, norm_one_add_mul_I, clog_one_add_mul_I,
        Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, zero_add, mul_one]
      have hlogsq : (1 / 2 * Real.log (1 + v ^ 2)) * (1 / 2 * Real.log (1 + v ^ 2)) + Real.arctan v * Real.arctan v ≤ v ^ 2 := by
        simpa [sq] using norm_clog_one_add_mul_I_sq_le v hv0.le
      have hbase : Real.sqrt (1 + v ^ 2) ^ x ≤ Real.exp (9 / 4 * (π ^ 2 / (2 * x))) * Real.exp (t / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * x = x / 2 by ring,
          Real.rpow_def_of_pos (by positivity : 0 < 1 + v ^ 2), ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have htan := half_log_one_add_sq_tangent v v0 (by dsimp only [v0]; positivity) hv_gt.le
        have hlog0 := (log_one_add_bounds (v0 ^ 2) (sq_nonneg v0)).2
        have hxv0 : x * (v - v0) = t := by dsimp only [v0, t]; field_simp [hx0.ne']
        have hv0sq : x * ((1 / 2) * v0 ^ 2) = 9 / 4 * (π ^ 2 / (2 * x)) := by
          dsimp only [v0]; field_simp [hx0.ne']; ring
        have hstep := mul_le_mul_of_nonneg_left htan hx0.le
        have hstep2 : x * ((1 / 2) * Real.log (1 + v0 ^ 2)) ≤ x * ((1 / 2) * v0 ^ 2) := by nlinarith
        nlinarith
      exact mul_le_mul hbase hlogsq (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by positivity)
    have hW_le := W_ap_upper_tail M (by omega) v hv0
    have hBv_ge : (3 / 2) * c * π ≤ 2 * π * (M : ℝ) * v := by
      have hcx : c * x = 2 * π * (M : ℝ) := by dsimp only [c, B]; field_simp [hx0.ne']
      have hxv : 3 * π / 2 ≤ x * v := by linarith [(div_lt_iff₀ (show 0 < 2 * x by positivity)).mp hv_gt]
      have := mul_le_mul_of_nonneg_left hxv hc0.le
      calc (3 / 2) * c * π = c * (3 * π / 2) := by ring
        _ ≤ c * (x * v) := this
        _ = (c * x) * v := by ring
        _ = 2 * π * (M : ℝ) * v := by rw [hcx]
    have hden_ge : (1 - e2_ub) ^ 2 ≤ (1 - Real.exp (-2 * π * (M : ℝ) * v)) ^ 2 :=
      pow_le_pow_left₀ h1e_pos.le (by linarith [Real.exp_le_exp.mpr (show -2 * π * (M : ℝ) * v ≤ -(3 / 2) * c * π by linarith)]) 2
    have hW2 : W_ap M v ≤ Real.exp (-2 * π * (M : ℝ) * v) * (2 * π * v / (1 + π * v)) / (1 - e2_ub) ^ 2 :=
      hW_le.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1e_pos) hden_ge)
    have h1pv_ge : 1 + 3 * (π ^ 2 / (2 * x)) ≤ 1 + π * v := by
      have hxv : 3 * π / 2 ≤ x * v := by linarith [(div_lt_iff₀ (show 0 < 2 * x by positivity)).mp hv_gt]
      have := mul_le_mul_of_nonneg_left hxv Real.pi_pos.le
      have : 3 * (π ^ 2 / (2 * x)) ≤ π * v := by
        rw [show 3 * (π ^ 2 / (2 * x)) = (3 * π / 2 * π) / x by ring, div_le_iff₀ hx0]; nlinarith
      linarith
    have hdiv_K : Real.exp (9 / 4 * (π ^ 2 / (2 * x))) / (1 + π * v) ≤ K_t2b := by
      rw [div_le_iff₀ (by positivity)]
      exact hK.trans (mul_le_mul_of_nonneg_left h1pv_ge hK0)
    have hBv_eq : -2 * π * (M : ℝ) * v = -(3 / 2) * c * π + (-c * t) := by
      have hcx : c * x = 2 * π * (M : ℝ) := by dsimp only [c, B]; field_simp [hx0.ne']
      dsimp only [t]; linear_combination v * hcx
    have hexp_eq : Real.exp (t / 2) * Real.exp (-2 * π * (M : ℝ) * v) =
        Real.exp (-(3 / 2) * c * π) * Real.exp (-(c - 1 / 2) * t) := by
      rw [hBv_eq, Real.exp_add, ← mul_assoc, mul_comm (Real.exp (t / 2)), mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hv3_eq : v ^ 2 * (2 * π * v) = (h / x ^ 2) * (x * v) ^ 3 := by
      dsimp only [h]; field_simp [hx0.ne']
    have hprod := mul_le_mul hR2_le hW2 (W_ap_nonneg M (by omega) v hv0) (by positivity)
    refine hprod.trans ?_
    calc
      Real.exp (9 / 4 * (π ^ 2 / (2 * x))) * Real.exp (t / 2) * v ^ 2 *
          (Real.exp (-2 * π * (M : ℝ) * v) * (2 * π * v / (1 + π * v)) / (1 - e2_ub) ^ 2)
        = (Real.exp (9 / 4 * (π ^ 2 / (2 * x))) / (1 + π * v)) *
            ((1 / (1 - e2_ub) ^ 2) * (Real.exp (t / 2) * Real.exp (-2 * π * (M : ℝ) * v)) * (v ^ 2 * (2 * π * v))) := by ring
      _ = (Real.exp (9 / 4 * (π ^ 2 / (2 * x))) / (1 + π * v)) *
            ((1 / (1 - e2_ub) ^ 2) * Real.exp (-(3 / 2) * c * π) * (h / x ^ 2) * ((x * v) ^ 3 * Real.exp (-(c - 1 / 2) * t))) := by
            rw [hexp_eq, hv3_eq]; ring
      _ ≤ K_t2b * ((1 / (1 - e2_ub) ^ 2) * Real.exp (-(3 / 2) * c * π) * (h / x ^ 2) * ((x * v) ^ 3 * Real.exp (-(c - 1 / 2) * t))) :=
            mul_le_mul_of_nonneg_right hdiv_K (by positivity)
      _ = _ := by ring
  have hi_maj : IntegrableOn (fun v => (1 / (1 - e2_ub) ^ 2) * K_t2b * Real.exp (-(3 / 2) * c * π) * (h / x ^ 2) *
      ((x * v) ^ 3 * Real.exp (-(c - 1 / 2) * (x * v - 3 * π / 2)))) (Ioi (3 * π / (2 * x))) volume := by
    have hlam : 0 < (c - 1 / 2) * x := by nlinarith
    have h1 := (integrableOn_pow_mul_exp_neg_Ioi 3 ((c - 1 / 2) * x) hlam).mono_set
      (fun v (hv : 3 * π / (2 * x) < v) => lt_trans (by positivity) hv)
    refine IntegrableOn.congr_fun (Integrable.const_mul h1 ((1 / (1 - e2_ub) ^ 2) * K_t2b * Real.exp (-(3 / 2) * c * π) * (h / x ^ 2) * x ^ 3 *
      Real.exp ((c - 1 / 2) * (3 * π / 2)))) ?_ measurableSet_Ioi
    intro v _
    have he : Real.exp ((c - 1 / 2) * (3 * π / 2)) * Real.exp (-((c - 1 / 2) * x) * v) =
        Real.exp (-(c - 1 / 2) * (x * v - 3 * π / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      _ = (1 / (1 - e2_ub) ^ 2) * K_t2b * Real.exp (-(3 / 2) * c * π) * (h / x ^ 2) * (x * v) ^ 3 *
            (Real.exp ((c - 1 / 2) * (3 * π / 2)) * Real.exp (-((c - 1 / 2) * x) * v)) := by ring
      _ = _ := by rw [he]; ring
  have hi_lhs : IntegrableOn (fun v => |R2 v| * W_ap M v) (Ioi (3 * π / (2 * x))) volume := by
    have hcR2 : ContinuousOn (fun v => |R2 v|) (Ioi (3 * π / (2 * x))) :=
      (continuous_abs.comp (continuous_neg.comp (continuous_im_fc2_one_add_mul_I x (by linarith)))).continuousOn
    have hcW : ContinuousOn (W_ap M) (Ioi (3 * π / (2 * x))) :=
      (continuousOn_W_ap M (by omega)).mono (fun v (hv : 3 * π / (2 * x) < v) => lt_trans (by positivity) hv)
    exact hi_maj.mono' ((hcR2.mul hcW).aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (W_ap_nonneg M (by omega) v (lt_trans (by positivity) hv)))]
          exact hpw v hv)
  have hint_le := setIntegral_mono_on hi_lhs hi_maj measurableSet_Ioi hpw
  refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_comp_mul_left_Ioi (fun u => u ^ 3 * Real.exp (-(c - 1 / 2) * (u - 3 * π / 2))) (3 * π / (2 * x)) hx0]
  simp only [show x * (3 * π / (2 * x)) = 3 * π / 2 by field_simp [hx0.ne'], smul_eq_mul]
  rw [integral_Ioi_shift]
  have hcon : (fun t : ℝ => (3 * π / 2 + t) ^ 3 * Real.exp (-(c - 1 / 2) * (3 * π / 2 + t - 3 * π / 2))) =
      fun t => (3 * π / 2 + t) ^ 3 * Real.exp (-(c - 1 / 2) * t) := by funext t; congr 2; ring
  rw [hcon, integral_shifted_u3_Ioi (3 * π / 2) (c - 1 / 2) (by linarith)]
  set E := Real.exp (-(3 / 2) * c * π)
  set P := (3 * π / 2) ^ 3 / (c - 1 / 2) + 3 * (3 * π / 2) ^ 2 / (c - 1 / 2) ^ 2 +
    6 * (3 * π / 2) / (c - 1 / 2) ^ 3 + 6 / (c - 1 / 2) ^ 4
  dsimp only [h]
  field_simp [hx0.ne']

lemma T2_box_principal_lower (M : ℕ) (hM : 4 ≤ M) (x c_lo c_hi x_lo e_lo1 e_lo2 : ℝ)
    (hx8 : 8 ≤ x) (hclo_pos : 157 / 100 ≤ c_lo) (hclo : c_lo ≤ 2 * π * (M : ℝ) / x) (hchi : 2 * π * (M : ℝ) / x ≤ c_hi)
    (hxlo_pos : 8 ≤ x_lo) (hxlo : x_lo ≤ x)
    (he_lo1 : e_lo1 ≤ Real.exp (-((9 / 8 * c_hi) * (31416 / 10000 : ℝ))))
    (he_lo2 : e_lo2 ≤ Real.exp (-((9 / 4 * c_hi) * (31416 / 10000 : ℝ)))) :
    let R2 : ℝ → ℝ := fun v => -((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2).im
    let h : ℝ := 2 * π / x
    (1 - 1 / x_lo) * ((24 * (9 / 8 * c_hi) * ((9 / 8 * c_hi) ^ 2 - 1) / ((9 / 8 * c_hi) ^ 2 + 1) ^ 4 * (1 + e_lo1) +
        ((31415 / 10000 : ℝ) ^ 3 / ((9 / 8 * c_hi) ^ 2 + 1) + 6 * (31415 / 10000 : ℝ) ^ 2 * (9 / 8 * c_hi) / ((9 / 8 * c_hi) ^ 2 + 1) ^ 2 +
          6 * (31415 / 10000 : ℝ) * (3 * (9 / 8 * c_hi) ^ 2 - 1) / ((9 / 8 * c_hi) ^ 2 + 1) ^ 3) * e_lo1) +
      2 * (24 * (9 / 4 * c_hi) * ((9 / 4 * c_hi) ^ 2 - 1) / ((9 / 4 * c_hi) ^ 2 + 1) ^ 4 * (1 + e_lo2) +
        ((31415 / 10000 : ℝ) ^ 3 / ((9 / 4 * c_hi) ^ 2 + 1) + 6 * (31415 / 10000 : ℝ) ^ 2 * (9 / 4 * c_hi) / ((9 / 4 * c_hi) ^ 2 + 1) ^ 2 +
          6 * (31415 / 10000 : ℝ) * (3 * (9 / 4 * c_hi) ^ 2 - 1) / ((9 / 4 * c_hi) ^ 2 + 1) ^ 3) * e_lo2)) ≤
      (x ^ 3 / h) * (∫ v in (0 : ℝ)..(π / x), R2 v * W_ap M v) := by
  dsimp only
  let R2 : ℝ → ℝ := fun v => -((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2).im
  let B : ℝ := 2 * π * (M : ℝ)
  let c : ℝ := B / x
  let h : ℝ := 2 * π / x
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < h := by dsimp only [h]; positivity
  have hc_hi_ge : 1 ≤ 9 / 8 * c_hi := by linarith
  have hc_hi2_ge : 1 ≤ 9 / 4 * c_hi := by linarith
  have hmono : (∫ v in (0 : ℝ)..(π / x), (1 - 1 / x) * v ^ 2 * Real.sin (x * v) *
        (2 * π * v * Real.exp (-(9 / 8 * c_hi) * (x * v)) + 4 * π * v * Real.exp (-(9 / 4 * c_hi) * (x * v)))) ≤
      ∫ v in (0 : ℝ)..(π / x), R2 v * W_ap M v := by
    have hiL : IntervalIntegrable (fun v => (1 - 1 / x) * v ^ 2 * Real.sin (x * v) *
        (2 * π * v * Real.exp (-(9 / 8 * c_hi) * (x * v)) + 4 * π * v * Real.exp (-(9 / 4 * c_hi) * (x * v)))) volume 0 (π / x) :=
      (by fun_prop : Continuous _).intervalIntegrable 0 (π / x)
    have hiR : IntegrableOn (fun v => R2 v * W_ap M v) (Ioc 0 (π / x)) volume :=
      (R2_mul_W_ap_integrableOn M (by omega) x (by linarith)).mono_set (fun v hv => hv.1)
    rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity)]
    apply setIntegral_mono_on (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity) |>.mp hiL) hiR measurableSet_Ioc
    intro v hv
    have hv0 : 0 < v := hv.1
    have h1 := neg_im_fc2_lower_on_Ioc x v (by linarith) hv0 hv.2
    have h2 := W_ap_lower_r12 M (by omega) v hv0
    have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
    have hcx : c * x = 2 * π * (M : ℝ) := by dsimp only [c, B]; field_simp [hx0.ne']
    have hxv0 : 0 < x * v := mul_pos hx0 hv0
    have h2pv : 0 < 2 * π * v := by positivity
    have hexp1 : Real.exp (-(9 / 8 * c_hi) * (x * v)) ≤ Real.exp (-2 * π * ((M : ℝ) + 1 / 2) * v) := by
      apply Real.exp_le_exp.mpr
      have heq : -(9 / 8 * c_hi) * (x * v) ≤ -(9 / 8 * c) * (x * v) := by nlinarith only [hchi, hxv0]
      have heq2 : -(9 / 8 * c) * (x * v) = -(9 / 8) * (M : ℝ) * (2 * π * v) := by
        calc -(9 / 8 * c) * (x * v) = -(9 / 8) * (c * x) * v := by ring
          _ = -(9 / 8) * (2 * π * (M : ℝ)) * v := by rw [hcx]
          _ = _ := by ring
      have htarget : -2 * π * ((M : ℝ) + 1 / 2) * v = -((M : ℝ) + 1 / 2) * (2 * π * v) := by ring
      nlinarith only [heq, heq2, htarget, h2pv, hM4]
    have hexp2 : Real.exp (-(9 / 4 * c_hi) * (x * v)) ≤ Real.exp (-4 * π * ((M : ℝ) + 1 / 2) * v) := by
      apply Real.exp_le_exp.mpr
      have heq : -(9 / 4 * c_hi) * (x * v) ≤ -(9 / 4 * c) * (x * v) := by nlinarith only [hchi, hxv0]
      have heq2 : -(9 / 4 * c) * (x * v) = -(9 / 4) * (M : ℝ) * (2 * π * v) := by
        calc -(9 / 4 * c) * (x * v) = -(9 / 4) * (c * x) * v := by ring
          _ = -(9 / 4) * (2 * π * (M : ℝ)) * v := by rw [hcx]
          _ = _ := by ring
      have htarget : -4 * π * ((M : ℝ) + 1 / 2) * v = -(2 * (M : ℝ) + 1) * (2 * π * v) := by ring
      nlinarith only [heq, heq2, htarget, h2pv, hM4]
    have hW_lo : 2 * π * v * Real.exp (-(9 / 8 * c_hi) * (x * v)) +
        4 * π * v * Real.exp (-(9 / 4 * c_hi) * (x * v)) ≤ W_ap M v := by
      have ha := mul_le_mul_of_nonneg_left hexp1 (show 0 ≤ 2 * π * v by positivity)
      have hb := mul_le_mul_of_nonneg_left hexp2 (show 0 ≤ 4 * π * v by positivity)
      linarith
    have hsin_nn : 0 ≤ (1 - 1 / x) * v ^ 2 * Real.sin (x * v) := by
      have : 1 / x ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hx8
      have : 0 ≤ Real.sin (x * v) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ((le_div_iff₀' hx0).mp hv.2)
      have : 0 ≤ 1 - 1 / x := by linarith
      positivity
    exact mul_le_mul h1 hW_lo (by positivity) (hsin_nn.trans h1)
  have hcov : (x ^ 3 / h) * (∫ v in (0 : ℝ)..(π / x), (1 - 1 / x) * v ^ 2 * Real.sin (x * v) *
        (2 * π * v * Real.exp (-(9 / 8 * c_hi) * (x * v)) + 4 * π * v * Real.exp (-(9 / 4 * c_hi) * (x * v)))) =
      (1 - 1 / x) * ((∫ u in (0 : ℝ)..π, u ^ 3 * Real.sin u * Real.exp (-(9 / 8 * c_hi) * u)) +
        2 * ∫ u in (0 : ℝ)..π, u ^ 3 * Real.sin u * Real.exp (-(9 / 4 * c_hi) * u)) := by
    have hfun : (fun v : ℝ => (1 - 1 / x) * v ^ 2 * Real.sin (x * v) *
          (2 * π * v * Real.exp (-(9 / 8 * c_hi) * (x * v)) + 4 * π * v * Real.exp (-(9 / 4 * c_hi) * (x * v)))) =
        fun v => ((1 - 1 / x) * (h / x ^ 2)) *
          ((x * v) ^ 3 * Real.sin (x * v) * Real.exp (-(9 / 8 * c_hi) * (x * v)) +
            2 * ((x * v) ^ 3 * Real.sin (x * v) * Real.exp (-(9 / 4 * c_hi) * (x * v)))) := by
      funext v; dsimp only [h]; field_simp [hx0.ne']; ring
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable 0 (π / x))
        ((by fun_prop : Continuous _).intervalIntegrable 0 (π / x)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun u => u ^ 3 * Real.sin u * Real.exp (-(9 / 8 * c_hi) * u)) hx0.ne',
      intervalIntegral.integral_comp_mul_left (fun u => u ^ 3 * Real.sin u * Real.exp (-(9 / 4 * c_hi) * u)) hx0.ne']
    simp only [mul_zero, mul_div_cancel₀ _ hx0.ne', smul_eq_mul]
    set I1 := ∫ u in (0 : ℝ)..π, u ^ 3 * Real.sin u * Real.exp (-(9 / 8 * c_hi) * u)
    set I2 := ∫ u in (0 : ℝ)..π, u ^ 3 * Real.sin u * Real.exp (-(9 / 4 * c_hi) * u)
    field_simp [hx0.ne', hh0.ne']
  have h1 := J3_lower_rat (9 / 8 * c_hi) e_lo1 hc_hi_ge he_lo1
  have h2 := J3_lower_rat (9 / 4 * c_hi) e_lo2 hc_hi2_ge he_lo2
  have h1x : 1 - 1 / x_lo ≤ 1 - 1 / x := by
    have := one_div_le_one_div_of_le (by linarith) hxlo
    linarith
  have hJpos : 0 ≤ (∫ u in (0 : ℝ)..π, u ^ 3 * Real.sin u * Real.exp (-(9 / 8 * c_hi) * u)) +
      2 * ∫ u in (0 : ℝ)..π, u ^ 3 * Real.sin u * Real.exp (-(9 / 4 * c_hi) * u) := by
    have ha : 0 ≤ ∫ u in (0 : ℝ)..π, u ^ 3 * Real.sin u * Real.exp (-(9 / 8 * c_hi) * u) :=
      intervalIntegral.integral_nonneg Real.pi_pos.le (fun u hu =>
        mul_nonneg (mul_nonneg (pow_nonneg hu.1 3) (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)) (Real.exp_nonneg _))
    have hb : 0 ≤ ∫ u in (0 : ℝ)..π, u ^ 3 * Real.sin u * Real.exp (-(9 / 4 * c_hi) * u) :=
      intervalIntegral.integral_nonneg Real.pi_pos.le (fun u hu =>
        mul_nonneg (mul_nonneg (pow_nonneg hu.1 3) (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)) (Real.exp_nonneg _))
    linarith
  have hstep1 : (1 - 1 / x_lo) * ((24 * (9 / 8 * c_hi) * ((9 / 8 * c_hi) ^ 2 - 1) / ((9 / 8 * c_hi) ^ 2 + 1) ^ 4 * (1 + e_lo1) +
        ((31415 / 10000 : ℝ) ^ 3 / ((9 / 8 * c_hi) ^ 2 + 1) + 6 * (31415 / 10000 : ℝ) ^ 2 * (9 / 8 * c_hi) / ((9 / 8 * c_hi) ^ 2 + 1) ^ 2 +
          6 * (31415 / 10000 : ℝ) * (3 * (9 / 8 * c_hi) ^ 2 - 1) / ((9 / 8 * c_hi) ^ 2 + 1) ^ 3) * e_lo1) +
      2 * (24 * (9 / 4 * c_hi) * ((9 / 4 * c_hi) ^ 2 - 1) / ((9 / 4 * c_hi) ^ 2 + 1) ^ 4 * (1 + e_lo2) +
        ((31415 / 10000 : ℝ) ^ 3 / ((9 / 4 * c_hi) ^ 2 + 1) + 6 * (31415 / 10000 : ℝ) ^ 2 * (9 / 4 * c_hi) / ((9 / 4 * c_hi) ^ 2 + 1) ^ 2 +
          6 * (31415 / 10000 : ℝ) * (3 * (9 / 4 * c_hi) ^ 2 - 1) / ((9 / 4 * c_hi) ^ 2 + 1) ^ 3) * e_lo2)) ≤
      (1 - 1 / x) * ((∫ u in (0 : ℝ)..π, u ^ 3 * Real.sin u * Real.exp (-(9 / 8 * c_hi) * u)) +
        2 * ∫ u in (0 : ℝ)..π, u ^ 3 * Real.sin u * Real.exp (-(9 / 4 * c_hi) * u)) := by
    have h1xl0 : 0 ≤ 1 - 1 / x_lo := by
      have : 1 / x_lo ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hxlo_pos
      linarith
    calc
      _ ≤ (1 - 1 / x_lo) * ((∫ u in (0 : ℝ)..π, u ^ 3 * Real.sin u * Real.exp (-(9 / 8 * c_hi) * u)) +
            2 * ∫ u in (0 : ℝ)..π, u ^ 3 * Real.sin u * Real.exp (-(9 / 4 * c_hi) * u)) :=
            mul_le_mul_of_nonneg_left (by linarith) h1xl0
      _ ≤ _ := mul_le_mul_of_nonneg_right h1x hJpos
  have hstep2 := mul_le_mul_of_nonneg_left hmono (show 0 ≤ x ^ 3 / h by positivity)
  rw [hcov] at hstep2
  exact hstep1.trans hstep2

lemma T2_monotone_box (M : ℕ) (hM : 4 ≤ M) (x : ℝ) (hx8 : 8 ≤ x) (hxM : x ≤ 4 * (M : ℝ))
    (c_lo c_hi x_lo K_t2b e_lo1 e_lo2 e1_ub e2_ub eT_lo : ℝ)
    (hclo_pos : 157 / 100 ≤ c_lo) (hclo : c_lo ≤ 2 * π * (M : ℝ) / x) (hchi : 2 * π * (M : ℝ) / x ≤ c_hi)
    (hxlo_pos : 8 ≤ x_lo) (hxlo : x_lo ≤ x) (hK1 : 1 ≤ K_t2b)
    (hKmax : Real.exp (9 / 4 * ((31416 / 10000 : ℝ) ^ 2 / (2 * x_lo))) ≤
        K_t2b * (1 + 3 * ((31416 / 10000 : ℝ) ^ 2 / (2 * x_lo))))
    (he_lo1 : e_lo1 ≤ Real.exp (-((9 / 8 * c_hi) * (31416 / 10000 : ℝ))))
    (he_lo2 : e_lo2 ≤ Real.exp (-((9 / 4 * c_hi) * (31416 / 10000 : ℝ))))
    (he1_ub : Real.exp (-(c_lo * (31415 / 10000 : ℝ))) ≤ e1_ub) (he1_lt : e1_ub < 1)
    (he2_ub : Real.exp (-((3 / 2 : ℝ) * c_lo * (31415 / 10000 : ℝ))) ≤ e2_ub) (he2_lt : e2_ub < 1)
    (heT_lo : eT_lo ≤ Real.exp (-(((27 / 32 : ℝ) * c_lo) * ((31416 / 10000 : ℝ) / 2)))) (_heT0 : 0 ≤ eT_lo)
    (hcert :
      let p_hi : ℝ := 31416 / 10000
      let p_lo : ℝ := 31415 / 10000
      let c1 : ℝ := (27 / 32) * c_lo
      let c2 : ℝ := c_lo - 1 / 2
      let s1 : ℝ := (9 / 8 * c_hi) ^ 2 + 1
      let s2 : ℝ := (9 / 4 * c_hi) ^ 2 + 1
      let j3_1 : ℝ := 24 * (9 / 8 * c_hi) * ((9 / 8 * c_hi) ^ 2 - 1) / s1 ^ 4 * (1 + e_lo1) +
        (p_lo ^ 3 / s1 + 6 * p_lo ^ 2 * (9 / 8 * c_hi) / s1 ^ 2 + 6 * p_lo * (3 * (9 / 8 * c_hi) ^ 2 - 1) / s1 ^ 3) * e_lo1
      let j3_2 : ℝ := 24 * (9 / 4 * c_hi) * ((9 / 4 * c_hi) ^ 2 - 1) / s2 ^ 4 * (1 + e_lo2) +
        (p_lo ^ 3 / s2 + 6 * p_lo ^ 2 * (9 / 4 * c_hi) / s2 ^ 2 + 6 * p_lo * (3 * (9 / 4 * c_hi) ^ 2 - 1) / s2 ^ 3) * e_lo2
      let t2a : ℝ := (1 / (1 - e1_ub) ^ 2) * e1_ub *
        ((p_hi ^ 3 / c1 + 3 * p_hi ^ 2 / c1 ^ 2 + 6 * p_hi / c1 ^ 3 + 6 / c1 ^ 4) -
         eT_lo * ((3 / 2 * p_lo) ^ 3 / c1 + 3 * (3 / 2 * p_lo) ^ 2 / c1 ^ 2 + 6 * (3 / 2 * p_lo) / c1 ^ 3 + 6 / c1 ^ 4))
      let t2b : ℝ := (1 / (1 - e2_ub) ^ 2) * K_t2b * e2_ub *
        ((3 / 2 * p_hi) ^ 3 / c2 + 3 * (3 / 2 * p_hi) ^ 2 / c2 ^ 2 + 6 * (3 / 2 * p_hi) / c2 ^ 3 + 6 / c2 ^ 4)
      t2a + t2b + (3 / 100 : ℝ) / c_lo ^ 5 ≤ (1 - 1 / x_lo) * (j3_1 + 2 * j3_2)) :
    trapezoidal_integral (fun t : ℝ => t ^ x * Real.log t ^ 2) M 0 1 ≤
      trapezoidal_integral (fun t : ℝ => t ^ x * Real.log t ^ 2) (M + 1) 0 1 := by
  apply T2_ap_reduction M hM x (by linarith only [hx8])
  dsimp only
  let R2 : ℝ → ℝ := fun v => -((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2).im
  let L2 : ℝ → ℝ := fun v => -(((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im
  let B : ℝ := 2 * π * (M : ℝ)
  let c : ℝ := B / x
  let h : ℝ := 2 * π / x
  have hx0 : 0 < x := by linarith only [hx8]
  have hc0 : 0 < c := by dsimp only [c, B]; positivity
  have hxlo0 : 0 < x_lo := by linarith only [hxlo_pos]
  have hclo0 : 0 < c_lo := by linarith only [hclo_pos]
  have hP2 := T2_box_principal_lower M hM x c_lo c_hi x_lo e_lo1 e_lo2 hx8 hclo_pos hclo hchi hxlo_pos hxlo he_lo1 he_lo2
  dsimp only at hP2
  -- 2. Tail A bound
  have hT2a : (x ^ 3 / h) * (∫ v in Ioc (π / x) (3 * π / (2 * x)), |R2 v| * W_ap M v) ≤
      (1 / (1 - e1_ub) ^ 2) * e1_ub *
        (((31416 / 10000 : ℝ) ^ 3 / ((27 / 32) * c_lo) + 3 * (31416 / 10000 : ℝ) ^ 2 / ((27 / 32) * c_lo) ^ 2 +
          6 * (31416 / 10000 : ℝ) / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4) -
         eT_lo * ((3 / 2 * (31415 / 10000 : ℝ)) ^ 3 / ((27 / 32) * c_lo) +
           3 * (3 / 2 * (31415 / 10000 : ℝ)) ^ 2 / ((27 / 32) * c_lo) ^ 2 +
           6 * (3 / 2 * (31415 / 10000 : ℝ)) / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4)) := by
    have he1 : Real.exp (-c * π) ≤ e1_ub :=
      (Real.exp_le_exp.mpr (by nlinarith only [Real.pi_gt_d4, hclo, hclo_pos])).trans he1_ub
    have hta := T2_tailA_bound M hM x (by linarith only [hx8]) hxM e1_ub ((27 / 32) * c_lo) he1 he1_lt
      (mul_pos (by norm_num) (by linarith only [hclo_pos])) (by linarith only [hclo])
    dsimp only at hta
    refine hta.trans ?_
    rw [integral_shifted_u3_Icc π (π / 2) ((27 / 32) * c_lo) (mul_pos (by norm_num) (by linarith only [hclo_pos]))]
    have hpi_hi : π ≤ (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
    have hpi_lo : (31415 / 10000 : ℝ) ≤ π := by linarith [Real.pi_gt_d4]
    have hF0 : π ^ 3 / ((27 / 32) * c_lo) + 3 * π ^ 2 / ((27 / 32) * c_lo) ^ 2 +
        6 * π / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4 ≤
        (31416 / 10000 : ℝ) ^ 3 / ((27 / 32) * c_lo) + 3 * (31416 / 10000 : ℝ) ^ 2 / ((27 / 32) * c_lo) ^ 2 +
        6 * (31416 / 10000 : ℝ) / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4 := by
      have : 0 ≤ π := Real.pi_pos.le
      gcongr
    have heT : eT_lo ≤ Real.exp (-((27 / 32) * c_lo) * (π / 2)) :=
      heT_lo.trans (Real.exp_le_exp.mpr (by nlinarith only [hpi_hi, hclo_pos]))
    have hFT : eT_lo * ((3 / 2 * (31415 / 10000 : ℝ)) ^ 3 / ((27 / 32) * c_lo) +
          3 * (3 / 2 * (31415 / 10000 : ℝ)) ^ 2 / ((27 / 32) * c_lo) ^ 2 +
          6 * (3 / 2 * (31415 / 10000 : ℝ)) / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4) ≤
        Real.exp (-((27 / 32) * c_lo) * (π / 2)) *
          ((π + π / 2) ^ 3 / ((27 / 32) * c_lo) + 3 * (π + π / 2) ^ 2 / ((27 / 32) * c_lo) ^ 2 +
           6 * (π + π / 2) / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4) := by
      have h32 : 3 / 2 * (31415 / 10000 : ℝ) ≤ π + π / 2 := by linarith
      have hpoly : (3 / 2 * (31415 / 10000 : ℝ)) ^ 3 / ((27 / 32) * c_lo) +
            3 * (3 / 2 * (31415 / 10000 : ℝ)) ^ 2 / ((27 / 32) * c_lo) ^ 2 +
            6 * (3 / 2 * (31415 / 10000 : ℝ)) / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4 ≤
          (π + π / 2) ^ 3 / ((27 / 32) * c_lo) + 3 * (π + π / 2) ^ 2 / ((27 / 32) * c_lo) ^ 2 +
            6 * (π + π / 2) / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4 := by gcongr
      exact mul_le_mul heT hpoly (by positivity) (Real.exp_nonneg _)
    have hdiff_nn : 0 ≤ (π ^ 3 / ((27 / 32) * c_lo) + 3 * π ^ 2 / ((27 / 32) * c_lo) ^ 2 +
          6 * π / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4) -
        Real.exp (-((27 / 32) * c_lo) * (π / 2)) *
          ((π + π / 2) ^ 3 / ((27 / 32) * c_lo) + 3 * (π + π / 2) ^ 2 / ((27 / 32) * c_lo) ^ 2 +
           6 * (π + π / 2) / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4) := by
      rw [← integral_shifted_u3_Icc π (π / 2) ((27 / 32) * c_lo) (by positivity)]
      exact intervalIntegral.integral_nonneg (by positivity) (fun t ht => by
        have ht0 : 0 ≤ t := ht.1
        positivity)
    have h1 : (1 / (1 - e1_ub) ^ 2) * Real.exp (-c * π) ≤ (1 / (1 - e1_ub) ^ 2) * e1_ub :=
      mul_le_mul_of_nonneg_left he1 (by positivity)
    exact mul_le_mul h1 (by linarith only [hF0, hFT]) hdiff_nn (mul_nonneg (by positivity) ((Real.exp_nonneg _).trans he1))
  -- 3. Tail B bound
  have hT2b : (x ^ 3 / h) * (∫ v in Ioi (3 * π / (2 * x)), |R2 v| * W_ap M v) ≤
      (1 / (1 - e2_ub) ^ 2) * K_t2b * e2_ub *
        ((3 / 2 * (31416 / 10000 : ℝ)) ^ 3 / (c_lo - 1 / 2) +
         3 * (3 / 2 * (31416 / 10000 : ℝ)) ^ 2 / (c_lo - 1 / 2) ^ 2 +
         6 * (3 / 2 * (31416 / 10000 : ℝ)) / (c_lo - 1 / 2) ^ 3 + 6 / (c_lo - 1 / 2) ^ 4) := by
    have he2 : Real.exp (-(3 / 2) * c * π) ≤ e2_ub :=
      (Real.exp_le_exp.mpr (by nlinarith only [Real.pi_gt_d4, hclo, hclo_pos])).trans he2_ub
    have hy_le : π ^ 2 / (2 * x) ≤ (31416 / 10000 : ℝ) ^ 2 / (2 * x_lo) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ Real.pi_pos.le (by linarith [Real.pi_lt_d4]) 2) (by positivity) (by linarith only [hxlo])
    have hK := exp_nine_fourth_le (π ^ 2 / (2 * x)) ((31416 / 10000 : ℝ) ^ 2 / (2 * x_lo)) K_t2b
      (by positivity) hy_le (by positivity) hK1 hKmax
    have htb := T2_tailB_bound M hM x (by linarith only [hx8]) hxM e2_ub K_t2b he2 he2_lt (by linarith only [hK1]) hK
    dsimp only at htb
    refine htb.trans ?_
    have hc2 : 0 < c_lo - 1 / 2 := by linarith only [hclo_pos]
    have hc2' : c_lo - 1 / 2 ≤ c - 1 / 2 := by linarith only [hclo]
    have hpoly : (3 * π / 2) ^ 3 / (c - 1 / 2) + 3 * (3 * π / 2) ^ 2 / (c - 1 / 2) ^ 2 +
        6 * (3 * π / 2) / (c - 1 / 2) ^ 3 + 6 / (c - 1 / 2) ^ 4 ≤
        (3 / 2 * (31416 / 10000 : ℝ)) ^ 3 / (c_lo - 1 / 2) +
        3 * (3 / 2 * (31416 / 10000 : ℝ)) ^ 2 / (c_lo - 1 / 2) ^ 2 +
        6 * (3 / 2 * (31416 / 10000 : ℝ)) / (c_lo - 1 / 2) ^ 3 + 6 / (c_lo - 1 / 2) ^ 4 := by
      have h32 : 3 * π / 2 ≤ 3 / 2 * (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
      have h320 : 0 ≤ 3 * π / 2 := by positivity
      have ha : (3 * π / 2) ^ 3 / (c - 1 / 2) ≤ (3 / 2 * (31416 / 10000 : ℝ)) ^ 3 / (c_lo - 1 / 2) :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ h320 h32 3) hc2 hc2'
      have hb : 3 * (3 * π / 2) ^ 2 / (c - 1 / 2) ^ 2 ≤ 3 * (3 / 2 * (31416 / 10000 : ℝ)) ^ 2 / (c_lo - 1 / 2) ^ 2 :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) (pow_le_pow_left₀ hc2.le hc2' 2)
      have hc' : 6 * (3 * π / 2) / (c - 1 / 2) ^ 3 ≤ 6 * (3 / 2 * (31416 / 10000 : ℝ)) / (c_lo - 1 / 2) ^ 3 :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) (pow_le_pow_left₀ hc2.le hc2' 3)
      have hd : 6 / (c - 1 / 2) ^ 4 ≤ 6 / (c_lo - 1 / 2) ^ 4 :=
        div_le_div₀ (by norm_num) (le_refl _) (by positivity) (pow_le_pow_left₀ hc2.le hc2' 4)
      linarith only [ha, hb, hc', hd]
    have h1 : (1 / (1 - e2_ub) ^ 2) * K_t2b * Real.exp (-(3 / 2) * c * π) ≤
        (1 / (1 - e2_ub) ^ 2) * K_t2b * e2_ub := by
      have : 0 ≤ (1 / (1 - e2_ub) ^ 2) * K_t2b := by positivity
      exact mul_le_mul_of_nonneg_left he2 this
    have hpoly0 : 0 ≤ (3 * π / 2) ^ 3 / (c - 1 / 2) + 3 * (3 * π / 2) ^ 2 / (c - 1 / 2) ^ 2 +
        6 * (3 * π / 2) / (c - 1 / 2) ^ 3 + 6 / (c - 1 / 2) ^ 4 := by
      have : 0 < c - 1 / 2 := by linarith only [hc2, hc2']
      positivity
    exact mul_le_mul h1 hpoly hpoly0 (mul_nonneg (by positivity) ((Real.exp_nonneg _).trans he2))
  -- 4. iv2 bound (since x >= 8)
  have hIV2 : (x ^ 3 / h) * (∫ v in Ioi (0 : ℝ), |L2 v| * W_ap M v) ≤ (3 / 100 : ℝ) / c_lo ^ 5 := by
    have hiv := iv2_c5_x8 M hM x hx8 hxM
    dsimp only at hiv
    have hcon : (∫ v in Ioi (0 : ℝ), |L2 v| * W_ap M v) =
        ∫ v in Ioi (0 : ℝ), |(((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im| * W_ap M v := by
      congr 1; funext v; dsimp only [L2]; rw [abs_neg]
    rw [hcon]
    have hdiv : (x ^ 3 / h) * ∫ v in Ioi (0 : ℝ),
        |(((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im| * W_ap M v ≤
        (3 / 100 : ℝ) / c ^ 5 := (le_div_iff₀' (by positivity)).mpr hiv
    refine hdiv.trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hclo0.le hclo 5)
  dsimp only at hcert
  exact (add_le_add (add_le_add hT2a hT2b) hIV2).trans (hcert.trans hP2)

lemma T2_unb_principal_lower (M : ℕ) (hM : 4 ≤ M) (x c_lo x_lo : ℝ) (hx45 : 9 / 2 ≤ x)
    (hclo_pos : 3 ≤ c_lo) (hclo : c_lo ≤ 2 * π * (M : ℝ) / x) (hxlo_pos : 9 / 2 ≤ x_lo) (hxlo : x_lo ≤ x) :
    let R2 : ℝ → ℝ := fun v => -((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2).im
    let c : ℝ := 2 * π * (M : ℝ) / x
    let h : ℝ := 2 * π / x
    (1 - 1 / x_lo) * (8 / 9 : ℝ) ^ 5 * 24 * (1 - 1 / c_lo ^ 2) / (1 + 1 / c_lo ^ 2) ^ 4 ≤
      c ^ 5 * ((x ^ 3 / h) * ∫ v in (0 : ℝ)..(π / x), R2 v * W_ap M v) := by
  dsimp only
  let R2 : ℝ → ℝ := fun v => -((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2).im
  let B : ℝ := 2 * π * (M : ℝ)
  let c : ℝ := B / x
  let h : ℝ := 2 * π / x
  have hx0 : 0 < x := by linarith
  have hc0 : 0 < c := by dsimp only [c, B]; positivity
  have hh0 : 0 < h := by dsimp only [h]; positivity
  have hmono : (∫ v in (0 : ℝ)..(π / x), (1 - 1 / x) * v ^ 2 * Real.sin (x * v) *
        (2 * π * v * Real.exp (-(9 / 8 * c) * (x * v)))) ≤
      ∫ v in (0 : ℝ)..(π / x), R2 v * W_ap M v := by
    have hiL : IntervalIntegrable (fun v => (1 - 1 / x) * v ^ 2 * Real.sin (x * v) *
        (2 * π * v * Real.exp (-(9 / 8 * c) * (x * v)))) volume 0 (π / x) :=
      (by fun_prop : Continuous _).intervalIntegrable 0 (π / x)
    have hiR : IntegrableOn (fun v => R2 v * W_ap M v) (Ioc 0 (π / x)) volume :=
      (R2_mul_W_ap_integrableOn M (by omega) x (by linarith)).mono_set (fun v hv => hv.1)
    rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity)]
    apply setIntegral_mono_on (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity) |>.mp hiL) hiR measurableSet_Ioc
    intro v hv
    have hv0 : 0 < v := hv.1
    have h1 := neg_im_fc2_lower_on_Ioc x v hx45 hv0 hv.2
    have h2 := W_ap_lower_r1 M (by omega) v hv0
    have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
    have hcx : c * x = 2 * π * (M : ℝ) := by dsimp only [c, B]; field_simp [hx0.ne']
    have h2pv : 0 < 2 * π * v := by positivity
    have hexp : Real.exp (-(9 / 8 * c) * (x * v)) ≤ Real.exp (-2 * π * ((M : ℝ) + 1 / 2) * v) := by
      apply Real.exp_le_exp.mpr
      have heq2 : -(9 / 8 * c) * (x * v) = -(9 / 8) * (M : ℝ) * (2 * π * v) := by
        calc -(9 / 8 * c) * (x * v) = -(9 / 8) * (c * x) * v := by ring
          _ = -(9 / 8) * (2 * π * (M : ℝ)) * v := by rw [hcx]
          _ = _ := by ring
      have htarget : -2 * π * ((M : ℝ) + 1 / 2) * v = -((M : ℝ) + 1 / 2) * (2 * π * v) := by ring
      nlinarith only [heq2, htarget, h2pv, hM4]
    have hW_lo : 2 * π * v * Real.exp (-(9 / 8 * c) * (x * v)) ≤ W_ap M v :=
      (mul_le_mul_of_nonneg_left hexp (by positivity)).trans h2
    have hsin_nn : 0 ≤ (1 - 1 / x) * v ^ 2 * Real.sin (x * v) := by
      have : 1 / x ≤ 2 / 9 := by rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
      have : 0 ≤ Real.sin (x * v) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ((le_div_iff₀' hx0).mp hv.2)
      have : 0 ≤ 1 - 1 / x := by linarith
      positivity
    exact mul_le_mul h1 hW_lo (by positivity) (hsin_nn.trans h1)
  have hcov : (x ^ 3 / h) * (∫ v in (0 : ℝ)..(π / x), (1 - 1 / x) * v ^ 2 * Real.sin (x * v) *
        (2 * π * v * Real.exp (-(9 / 8 * c) * (x * v)))) =
      (1 - 1 / x) * ∫ u in (0 : ℝ)..π, u ^ 3 * Real.sin u * Real.exp (-(9 / 8 * c) * u) := by
    have hfun : (fun v : ℝ => (1 - 1 / x) * v ^ 2 * Real.sin (x * v) *
          (2 * π * v * Real.exp (-(9 / 8 * c) * (x * v)))) =
        fun v => ((1 - 1 / x) * (h / x ^ 2)) *
          ((x * v) ^ 3 * Real.sin (x * v) * Real.exp (-(9 / 8 * c) * (x * v))) := by
      funext v; dsimp only [h]; field_simp [hx0.ne']
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun u => u ^ 3 * Real.sin u * Real.exp (-(9 / 8 * c) * u)) hx0.ne']
    simp only [mul_zero, mul_div_cancel₀ _ hx0.ne', smul_eq_mul]
    set I := ∫ u in (0 : ℝ)..π, u ^ 3 * Real.sin u * Real.exp (-(9 / 8 * c) * u)
    field_simp [hx0.ne', hh0.ne']
  have hJ3 := integral_J3 (9 / 8 * c) (by positivity)
  have hc98 : 3 ≤ 9 / 8 * c := by linarith
  have hJ3_ge : 24 * (9 / 8 * c) * ((9 / 8 * c) ^ 2 - 1) / ((9 / 8 * c) ^ 2 + 1) ^ 4 ≤
      ∫ u in (0 : ℝ)..π, u ^ 3 * Real.sin u * Real.exp (-(9 / 8 * c) * u) := by
    rw [hJ3]
    have h1 : 0 ≤ 24 * (9 / 8 * c) * ((9 / 8 * c) ^ 2 - 1) / ((9 / 8 * c) ^ 2 + 1) ^ 4 * Real.exp (-(9 / 8 * c) * π) := by
      have : 0 ≤ (9 / 8 * c) ^ 2 - 1 := by nlinarith only [hc98]
      positivity
    have h2 : 0 ≤ (π ^ 3 / ((9 / 8 * c) ^ 2 + 1) + 6 * π ^ 2 * (9 / 8 * c) / ((9 / 8 * c) ^ 2 + 1) ^ 2 +
        6 * π * (3 * (9 / 8 * c) ^ 2 - 1) / ((9 / 8 * c) ^ 2 + 1) ^ 3) * Real.exp (-(9 / 8 * c) * π) := by
      have : 0 ≤ 3 * (9 / 8 * c) ^ 2 - 1 := by nlinarith only [hc98]
      positivity
    linarith
  have hstep1 : c ^ 5 * ((1 - 1 / x) * (24 * (9 / 8 * c) * ((9 / 8 * c) ^ 2 - 1) / ((9 / 8 * c) ^ 2 + 1) ^ 4)) ≤
      c ^ 5 * ((x ^ 3 / h) * ∫ v in (0 : ℝ)..(π / x), R2 v * W_ap M v) := by
    have ha := mul_le_mul_of_nonneg_left hmono (show 0 ≤ x ^ 3 / h by positivity)
    rw [hcov] at ha
    have h1x0 : 0 ≤ 1 - 1 / x := by
      have : 1 / x ≤ 2 / 9 := by rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
      linarith
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hJ3_ge h1x0).trans ha) (by positivity)
  refine le_trans ?_ hstep1
  have halg : c ^ 5 * ((1 - 1 / x) * (24 * (9 / 8 * c) * ((9 / 8 * c) ^ 2 - 1) / ((9 / 8 * c) ^ 2 + 1) ^ 4)) =
      (1 - 1 / x) * (8 / 9 : ℝ) ^ 5 * 24 * (1 - 1 / (9 / 8 * c) ^ 2) / (1 + 1 / (9 / 8 * c) ^ 2) ^ 4 := by
    field_simp [hc0.ne']
  rw [halg]
  have h1x : 1 - 1 / x_lo ≤ 1 - 1 / x := by
    have := one_div_le_one_div_of_le (by linarith) hxlo; linarith
  have hc1 : 1 / (9 / 8 * c) ^ 2 ≤ 1 / c_lo ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have h1xlo0 : 0 ≤ 1 - 1 / x_lo := by
    have : 1 / x_lo ≤ 2 / 9 := by rw [div_le_div_iff₀ (by linarith only [hxlo_pos]) (by norm_num)]; linarith only [hxlo_pos]
    linarith
  have h1x0 : 0 ≤ 1 - 1 / x := by linarith only [h1x, h1xlo0]
  have h1c0 : 0 ≤ 1 - 1 / c_lo ^ 2 := by
    have : 1 / c_lo ^ 2 ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hclo_pos])
    linarith
  have hnum_le : (1 - 1 / x_lo) * (8 / 9 : ℝ) ^ 5 * 24 * (1 - 1 / c_lo ^ 2) ≤
      (1 - 1 / x) * (8 / 9 : ℝ) ^ 5 * 24 * (1 - 1 / (9 / 8 * c) ^ 2) := by
    gcongr
  have hden_le : (1 + 1 / (9 / 8 * c) ^ 2) ^ 4 ≤ (1 + 1 / c_lo ^ 2) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hc1]) 4
  have hnum_nn : 0 ≤ (1 - 1 / x_lo) * (8 / 9 : ℝ) ^ 5 * 24 * (1 - 1 / c_lo ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg h1xlo0 (by norm_num)) (by norm_num)) h1c0
  exact div_le_div₀ (hnum_nn.trans hnum_le) hnum_le (by positivity) hden_le

lemma T2_monotone_unbounded (M : ℕ) (hM : 4 ≤ M) (x : ℝ) (hx45 : 9 / 2 ≤ x) (hxM : x ≤ 4 * (M : ℝ))
    (c_lo x_lo C_iv2 e1_ub e2_ub exp94_ub : ℝ)
    (hclo_pos : 3 ≤ c_lo) (hclo : c_lo ≤ 2 * π * (M : ℝ) / x) (hxlo_pos : 9 / 2 ≤ x_lo) (hxlo : x_lo ≤ x)
    (he1_ub : Real.exp (-(c_lo * (31415 / 10000 : ℝ))) ≤ e1_ub) (he1_lt : e1_ub < 1)
    (he2_ub : Real.exp (-((3 / 2 : ℝ) * c_lo * (31415 / 10000 : ℝ))) ≤ e2_ub) (he2_lt : e2_ub < 1)
    (hexp94 : Real.exp (9 / 4 * ((31416 / 10000 : ℝ) ^ 2 / (2 * x_lo))) ≤ exp94_ub)
    (hiv2 : (2 * π * (M : ℝ) / x) ^ 5 * ((x ^ 3 / (2 * π / x)) * ∫ v in Ioi (0 : ℝ),
      |(((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im| * W_ap M v) ≤ C_iv2)
    (hcert :
      let p_hi : ℝ := 31416 / 10000
      let c1 : ℝ := (27 / 32) * c_lo
      let c2 : ℝ := c_lo - 1 / 2
      let c5_t2a : ℝ := c_lo ^ 5 * (1 / (1 - e1_ub) ^ 2) * e1_ub *
        (p_hi ^ 3 / c1 + 3 * p_hi ^ 2 / c1 ^ 2 + 6 * p_hi / c1 ^ 3 + 6 / c1 ^ 4)
      let c5_t2b : ℝ := c_lo ^ 5 * (1 / (1 - e2_ub) ^ 2) * exp94_ub * e2_ub *
        ((3 / 2 * p_hi) ^ 3 / c2 + 3 * (3 / 2 * p_hi) ^ 2 / c2 ^ 2 + 6 * (3 / 2 * p_hi) / c2 ^ 3 + 6 / c2 ^ 4)
      c5_t2a + c5_t2b + C_iv2 ≤
        (1 - 1 / x_lo) * (8 / 9 : ℝ) ^ 5 * 24 * (1 - 1 / c_lo ^ 2) / (1 + 1 / c_lo ^ 2) ^ 4) :
    trapezoidal_integral (fun t : ℝ => t ^ x * Real.log t ^ 2) M 0 1 ≤
      trapezoidal_integral (fun t : ℝ => t ^ x * Real.log t ^ 2) (M + 1) 0 1 := by
  apply T2_ap_reduction M hM x hx45
  dsimp only
  let R2 : ℝ → ℝ := fun v => -((1 + (v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log (1 + (v : ℂ) * Complex.I)) ^ 2).im
  let L2 : ℝ → ℝ := fun v => -(((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im
  let B : ℝ := 2 * π * (M : ℝ)
  let c : ℝ := B / x
  let h : ℝ := 2 * π / x
  have hx0 : 0 < x := by linarith only [hx45]
  have hc0 : 0 < c := by dsimp only [c, B]; positivity
  have hxlo0 : 0 < x_lo := by linarith only [hxlo_pos]
  have hclo0 : 0 < c_lo := by linarith only [hclo_pos]
  suffices hscaled : c ^ 5 * ((x ^ 3 / h) * ∫ v in Ioc (π / x) (3 * π / (2 * x)), |R2 v| * W_ap M v) +
      c ^ 5 * ((x ^ 3 / h) * ∫ v in Ioi (3 * π / (2 * x)), |R2 v| * W_ap M v) +
      c ^ 5 * ((x ^ 3 / h) * ∫ v in Ioi (0 : ℝ), |L2 v| * W_ap M v) ≤
      c ^ 5 * ((x ^ 3 / h) * ∫ v in (0 : ℝ)..(π / x), R2 v * W_ap M v) by
    have hpos : 0 < c ^ 5 := by positivity
    exact (mul_le_mul_iff_right₀ hpos).mp (by rw [mul_add, mul_add]; exact hscaled)
  have hP2 := T2_unb_principal_lower M hM x c_lo x_lo hx45 hclo_pos hclo hxlo_pos hxlo
  dsimp only at hP2
  -- 2. Tail A bound
  have hT2a : c ^ 5 * ((x ^ 3 / h) * ∫ v in Ioc (π / x) (3 * π / (2 * x)), |R2 v| * W_ap M v) ≤
      c_lo ^ 5 * (1 / (1 - e1_ub) ^ 2) * e1_ub *
        ((31416 / 10000 : ℝ) ^ 3 / ((27 / 32) * c_lo) + 3 * (31416 / 10000 : ℝ) ^ 2 / ((27 / 32) * c_lo) ^ 2 +
         6 * (31416 / 10000 : ℝ) / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4) := by
    have he1 : Real.exp (-c * π) ≤ e1_ub :=
      (Real.exp_le_exp.mpr (by nlinarith only [Real.pi_gt_d4, hclo, hclo_pos])).trans he1_ub
    have hc1_pos : 0 < (27 / 32 : ℝ) * c_lo := mul_pos (by norm_num) (by linarith only [hclo_pos])
    have hta := T2_tailA_bound M hM x hx45 hxM e1_ub ((27 / 32) * c_lo) he1 he1_lt hc1_pos (by linarith only [hclo])
    dsimp only at hta
    have hstep := mul_le_mul_of_nonneg_left hta (show 0 ≤ c ^ 5 by positivity)
    refine hstep.trans ?_
    rw [integral_shifted_u3_Icc π (π / 2) ((27 / 32) * c_lo) hc1_pos]
    have hdrop : (π ^ 3 / ((27 / 32) * c_lo) + 3 * π ^ 2 / ((27 / 32) * c_lo) ^ 2 +
          6 * π / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4) -
        Real.exp (-((27 / 32) * c_lo) * (π / 2)) *
          ((π + π / 2) ^ 3 / ((27 / 32) * c_lo) + 3 * (π + π / 2) ^ 2 / ((27 / 32) * c_lo) ^ 2 +
           6 * (π + π / 2) / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4) ≤
        (31416 / 10000 : ℝ) ^ 3 / ((27 / 32) * c_lo) + 3 * (31416 / 10000 : ℝ) ^ 2 / ((27 / 32) * c_lo) ^ 2 +
          6 * (31416 / 10000 : ℝ) / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4 := by
      have hsub : 0 ≤ Real.exp (-((27 / 32) * c_lo) * (π / 2)) *
          ((π + π / 2) ^ 3 / ((27 / 32) * c_lo) + 3 * (π + π / 2) ^ 2 / ((27 / 32) * c_lo) ^ 2 +
           6 * (π + π / 2) / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4) := by positivity
      have hpi : π ≤ 31416 / 10000 := by linarith [Real.pi_lt_d4]
      have h0 : 0 ≤ π := Real.pi_pos.le
      have hF0 : π ^ 3 / ((27 / 32) * c_lo) + 3 * π ^ 2 / ((27 / 32) * c_lo) ^ 2 +
          6 * π / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4 ≤
          (31416 / 10000 : ℝ) ^ 3 / ((27 / 32) * c_lo) + 3 * (31416 / 10000 : ℝ) ^ 2 / ((27 / 32) * c_lo) ^ 2 +
          6 * (31416 / 10000 : ℝ) / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4 := by gcongr
      linarith only [hsub, hF0]
    have hdec : c ^ 5 * Real.exp (-c * π) ≤ c_lo ^ 5 * e1_ub := by
      have ha := pow_mul_exp_neg_antitone 5 (by omega) π c_lo c Real.pi_pos
        (by rw [div_le_iff₀ Real.pi_pos]; push_cast; nlinarith only [Real.pi_gt_d4, hclo_pos]) hclo
      have h1 : -π * c = -c * π := by ring
      have h2 : -π * c_lo = -c_lo * π := by ring
      rw [h1, h2] at ha
      exact ha.trans (mul_le_mul_of_nonneg_left
        ((Real.exp_le_exp.mpr (by nlinarith only [Real.pi_gt_d4, hclo_pos])).trans he1_ub) (by positivity))
    calc
      c ^ 5 * ((1 / (1 - e1_ub) ^ 2) * Real.exp (-c * π) * _)
        ≤ c ^ 5 * ((1 / (1 - e1_ub) ^ 2) * Real.exp (-c * π) *
          ((31416 / 10000 : ℝ) ^ 3 / ((27 / 32) * c_lo) + 3 * (31416 / 10000 : ℝ) ^ 2 / ((27 / 32) * c_lo) ^ 2 +
           6 * (31416 / 10000 : ℝ) / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdrop (by positivity)) (by positivity)
      _ = (c ^ 5 * Real.exp (-c * π)) * ((1 / (1 - e1_ub) ^ 2) *
          ((31416 / 10000 : ℝ) ^ 3 / ((27 / 32) * c_lo) + 3 * (31416 / 10000 : ℝ) ^ 2 / ((27 / 32) * c_lo) ^ 2 +
           6 * (31416 / 10000 : ℝ) / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4)) := by ring
      _ ≤ (c_lo ^ 5 * e1_ub) * ((1 / (1 - e1_ub) ^ 2) *
          ((31416 / 10000 : ℝ) ^ 3 / ((27 / 32) * c_lo) + 3 * (31416 / 10000 : ℝ) ^ 2 / ((27 / 32) * c_lo) ^ 2 +
           6 * (31416 / 10000 : ℝ) / ((27 / 32) * c_lo) ^ 3 + 6 / ((27 / 32) * c_lo) ^ 4)) :=
          mul_le_mul_of_nonneg_right hdec (by positivity)
      _ = _ := by ring
  -- 3. Tail B bound
  have hT2b : c ^ 5 * ((x ^ 3 / h) * ∫ v in Ioi (3 * π / (2 * x)), |R2 v| * W_ap M v) ≤
      c_lo ^ 5 * (1 / (1 - e2_ub) ^ 2) * exp94_ub * e2_ub *
        ((3 / 2 * (31416 / 10000 : ℝ)) ^ 3 / (c_lo - 1 / 2) +
         3 * (3 / 2 * (31416 / 10000 : ℝ)) ^ 2 / (c_lo - 1 / 2) ^ 2 +
         6 * (3 / 2 * (31416 / 10000 : ℝ)) / (c_lo - 1 / 2) ^ 3 + 6 / (c_lo - 1 / 2) ^ 4) := by
    have he2 : Real.exp (-(3 / 2) * c * π) ≤ e2_ub :=
      (Real.exp_le_exp.mpr (by nlinarith only [Real.pi_gt_d4, hclo, hclo_pos])).trans he2_ub
    have hK0 : 0 ≤ exp94_ub := (Real.exp_nonneg _).trans hexp94
    have hK : Real.exp (9 / 4 * (π ^ 2 / (2 * x))) ≤ exp94_ub * (1 + 3 * (π ^ 2 / (2 * x))) := by
      have hy_le : π ^ 2 / (2 * x) ≤ (31416 / 10000 : ℝ) ^ 2 / (2 * x_lo) :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ Real.pi_pos.le (by linarith [Real.pi_lt_d4]) 2) (by positivity) (by linarith only [hxlo])
      have h1 := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy_le (by norm_num))).trans hexp94
      have h2 : exp94_ub ≤ exp94_ub * (1 + 3 * (π ^ 2 / (2 * x))) := by
        have : 0 ≤ 3 * (π ^ 2 / (2 * x)) := by positivity
        nlinarith only [hK0, this]
      exact h1.trans h2
    have htb := T2_tailB_bound M hM x hx45 hxM e2_ub exp94_ub he2 he2_lt hK0 hK
    dsimp only at htb
    have hstep := mul_le_mul_of_nonneg_left htb (show 0 ≤ c ^ 5 by positivity)
    refine hstep.trans ?_
    have hdec : c ^ 5 * Real.exp (-(3 / 2) * c * π) ≤ c_lo ^ 5 * e2_ub := by
      have ha := pow_mul_exp_neg_antitone 5 (by omega) ((3 / 2) * π) c_lo c (by positivity)
        (by rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith only [Real.pi_gt_d4, hclo_pos]) hclo
      have h1 : -((3 / 2) * π) * c = -(3 / 2) * c * π := by ring
      have h2 : -((3 / 2) * π) * c_lo = -(3 / 2) * c_lo * π := by ring
      rw [h1, h2] at ha
      exact ha.trans (mul_le_mul_of_nonneg_left
        ((Real.exp_le_exp.mpr (by nlinarith only [Real.pi_gt_d4, hclo_pos])).trans he2_ub) (by positivity))
    have hc2 : 0 < c_lo - 1 / 2 := by linarith only [hclo_pos]
    have hc2' : c_lo - 1 / 2 ≤ c - 1 / 2 := by linarith only [hclo]
    have hpoly : (3 * π / 2) ^ 3 / (c - 1 / 2) + 3 * (3 * π / 2) ^ 2 / (c - 1 / 2) ^ 2 +
        6 * (3 * π / 2) / (c - 1 / 2) ^ 3 + 6 / (c - 1 / 2) ^ 4 ≤
        (3 / 2 * (31416 / 10000 : ℝ)) ^ 3 / (c_lo - 1 / 2) +
        3 * (3 / 2 * (31416 / 10000 : ℝ)) ^ 2 / (c_lo - 1 / 2) ^ 2 +
        6 * (3 / 2 * (31416 / 10000 : ℝ)) / (c_lo - 1 / 2) ^ 3 + 6 / (c_lo - 1 / 2) ^ 4 := by
      have h32 : 3 * π / 2 ≤ 3 / 2 * (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
      have h320 : 0 ≤ 3 * π / 2 := by positivity
      have ha : (3 * π / 2) ^ 3 / (c - 1 / 2) ≤ (3 / 2 * (31416 / 10000 : ℝ)) ^ 3 / (c_lo - 1 / 2) :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ h320 h32 3) hc2 hc2'
      have hb : 3 * (3 * π / 2) ^ 2 / (c - 1 / 2) ^ 2 ≤ 3 * (3 / 2 * (31416 / 10000 : ℝ)) ^ 2 / (c_lo - 1 / 2) ^ 2 :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) (pow_le_pow_left₀ hc2.le hc2' 2)
      have hc' : 6 * (3 * π / 2) / (c - 1 / 2) ^ 3 ≤ 6 * (3 / 2 * (31416 / 10000 : ℝ)) / (c_lo - 1 / 2) ^ 3 :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) (pow_le_pow_left₀ hc2.le hc2' 3)
      have hd : 6 / (c - 1 / 2) ^ 4 ≤ 6 / (c_lo - 1 / 2) ^ 4 :=
        div_le_div₀ (by norm_num) (le_refl _) (by positivity) (pow_le_pow_left₀ hc2.le hc2' 4)
      linarith only [ha, hb, hc', hd]
    have hpoly0 : 0 ≤ (3 * π / 2) ^ 3 / (c - 1 / 2) + 3 * (3 * π / 2) ^ 2 / (c - 1 / 2) ^ 2 +
        6 * (3 * π / 2) / (c - 1 / 2) ^ 3 + 6 / (c - 1 / 2) ^ 4 := by
      have : 0 < c - 1 / 2 := by linarith only [hc2, hc2']
      positivity
    set P := (3 * π / 2) ^ 3 / (c - 1 / 2) + 3 * (3 * π / 2) ^ 2 / (c - 1 / 2) ^ 2 +
      6 * (3 * π / 2) / (c - 1 / 2) ^ 3 + 6 / (c - 1 / 2) ^ 4
    calc
      c ^ 5 * ((1 / (1 - e2_ub) ^ 2) * exp94_ub * Real.exp (-(3 / 2) * c * π) * P)
        = ((1 / (1 - e2_ub) ^ 2) * exp94_ub) * (c ^ 5 * Real.exp (-(3 / 2) * c * π)) * P := by ring
      _ ≤ ((1 / (1 - e2_ub) ^ 2) * exp94_ub) * (c_lo ^ 5 * e2_ub) *
          ((3 / 2 * (31416 / 10000 : ℝ)) ^ 3 / (c_lo - 1 / 2) +
           3 * (3 / 2 * (31416 / 10000 : ℝ)) ^ 2 / (c_lo - 1 / 2) ^ 2 +
           6 * (3 / 2 * (31416 / 10000 : ℝ)) / (c_lo - 1 / 2) ^ 3 + 6 / (c_lo - 1 / 2) ^ 4) := by
          have : 0 ≤ (1 / (1 - e2_ub) ^ 2) * exp94_ub := by positivity
          have : 0 ≤ c ^ 5 * Real.exp (-(3 / 2) * c * π) := by positivity
          have : 0 ≤ c_lo ^ 5 * e2_ub := mul_nonneg (by positivity) ((Real.exp_nonneg _).trans he2_ub)
          gcongr
      _ = _ := by ring
  have hIV2 : c ^ 5 * ((x ^ 3 / h) * ∫ v in Ioi (0 : ℝ), |L2 v| * W_ap M v) ≤ C_iv2 := by
    have hcon : (∫ v in Ioi (0 : ℝ), |L2 v| * W_ap M v) =
        ∫ v in Ioi (0 : ℝ), |(((v : ℂ) * Complex.I) ^ (x : ℂ) * (Complex.log ((v : ℂ) * Complex.I)) ^ 2).im| * W_ap M v := by
      congr 1; funext v; dsimp only [L2]; rw [abs_neg]
    rw [hcon]; exact hiv2
  dsimp only at hcert
  exact (add_le_add (add_le_add hT2a hT2b) hIV2).trans (hcert.trans hP2)


lemma T2_monotone_ap (M : ℕ) (hM : 4 ≤ M) (x : ℝ) (hx45 : 9 / 2 ≤ x) (hxM : x ≤ 4 * (M : ℝ)) :
    trapezoidal_integral (fun t : ℝ => t ^ x * Real.log t ^ 2) M 0 1 ≤
      trapezoidal_integral (fun t : ℝ => t ^ x * Real.log t ^ 2) (M + 1) 0 1 := by
  have hx0 : 0 < x := by linarith
  have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have hc_ge0 : (15707 / 10000 : ℝ) ≤ 2 * π * (M : ℝ) / x := by
    rw [le_div_iff₀ hx0]; nlinarith [Real.pi_gt_d4]
  by_cases hc3 : 2 * π * (M : ℝ) / x ≤ 3
  · have hx8 : 8 ≤ x := by
      have h1 := (div_le_iff₀ hx0).mp hc3
      nlinarith [Real.pi_gt_d4]
    by_cases hb0 : 2 * π * (M : ℝ) / x ≤ (319 / 200 : ℝ)
    · exact T2_monotone_box M hM x hx8 hxM (15707 / 10000 : ℝ) (319 / 200 : ℝ) (25132 / 1595 : ℝ) (261 / 250 : ℝ) (1781 / 500000 : ℝ) (3 / 250000 : ℝ) (7197 / 1000000 : ℝ) (611 / 1000000 : ℝ) (1247 / 10000 : ℝ) (by norm_num) hc_ge0 hb0 (by norm_num) (by have h1 := (div_le_iff₀ hx0).mp hb0; nlinarith [Real.pi_gt_d4]) (by norm_num) (le_trans (exp_pos_le_scaled (9 / 4 * ((31416 / 10000 : ℝ) ^ 2 / (2 * (25132 / 1595 : ℝ)))) 2 (by decide) (by norm_num) (by norm_num)) (by norm_num)) (le_trans (by norm_num) (exp_neg_bounds_scaled ((9 / 8 * (319 / 200 : ℝ)) * (31416 / 10000 : ℝ)) 12 (by decide) (by norm_num) (by norm_num)).1) (le_trans (by norm_num) (exp_neg_bounds_scaled ((9 / 4 * (319 / 200 : ℝ)) * (31416 / 10000 : ℝ)) 23 (by decide) (by norm_num) (by norm_num)).1) (le_trans (exp_neg_bounds_scaled ((15707 / 10000 : ℝ) * (31415 / 10000 : ℝ)) 10 (by decide) (by norm_num) (by norm_num)).2 (by norm_num)) (by norm_num) (le_trans (exp_neg_bounds_scaled ((3 / 2 : ℝ) * (15707 / 10000 : ℝ) * (31415 / 10000 : ℝ)) 15 (by decide) (by norm_num) (by norm_num)).2 (by norm_num)) (by norm_num) (le_trans (by norm_num) (exp_neg_bounds_scaled (((27 / 32 : ℝ) * (15707 / 10000 : ℝ)) * ((31416 / 10000 : ℝ) / 2)) 5 (by decide) (by norm_num) (by norm_num)).1) (by norm_num) (by norm_num)
    ·
      by_cases hb1 : 2 * π * (M : ℝ) / x ≤ (327 / 200 : ℝ)
      · exact T2_monotone_box M hM x hx8 hxM (319 / 200 : ℝ) (327 / 200 : ℝ) (25132 / 1635 : ℝ) (1049 / 1000 : ℝ) (773 / 250000 : ℝ) (9 / 1000000 : ℝ) (6667 / 1000000 : ℝ) (109 / 200000 : ℝ) (483 / 4000 : ℝ) (by norm_num) (le_of_not_ge hb0) hb1 (by norm_num) (by have h1 := (div_le_iff₀ hx0).mp hb1; nlinarith [Real.pi_gt_d4]) (by norm_num) (le_trans (exp_pos_le_scaled (9 / 4 * ((31416 / 10000 : ℝ) ^ 2 / (2 * (25132 / 1635 : ℝ)))) 2 (by decide) (by norm_num) (by norm_num)) (by norm_num)) (le_trans (by norm_num) (exp_neg_bounds_scaled ((9 / 8 * (327 / 200 : ℝ)) * (31416 / 10000 : ℝ)) 12 (by decide) (by norm_num) (by norm_num)).1) (le_trans (by norm_num) (exp_neg_bounds_scaled ((9 / 4 * (327 / 200 : ℝ)) * (31416 / 10000 : ℝ)) 24 (by decide) (by norm_num) (by norm_num)).1) (le_trans (exp_neg_bounds_scaled ((319 / 200 : ℝ) * (31415 / 10000 : ℝ)) 11 (by decide) (by norm_num) (by norm_num)).2 (by norm_num)) (by norm_num) (le_trans (exp_neg_bounds_scaled ((3 / 2 : ℝ) * (319 / 200 : ℝ) * (31415 / 10000 : ℝ)) 16 (by decide) (by norm_num) (by norm_num)).2 (by norm_num)) (by norm_num) (le_trans (by norm_num) (exp_neg_bounds_scaled (((27 / 32 : ℝ) * (319 / 200 : ℝ)) * ((31416 / 10000 : ℝ) / 2)) 5 (by decide) (by norm_num) (by norm_num)).1) (by norm_num) (by norm_num)
      ·
        by_cases hb2 : 2 * π * (M : ℝ) / x ≤ (169 / 100 : ℝ)
        · exact T2_monotone_box M hM x hx8 hxM (327 / 200 : ℝ) (169 / 100 : ℝ) (12566 / 845 : ℝ) (529 / 500 : ℝ) (1273 / 500000 : ℝ) (3 / 500000 : ℝ) (147 / 25000 : ℝ) (451 / 1000000 : ℝ) (2863 / 25000 : ℝ) (by norm_num) (le_of_not_ge hb1) hb2 (by norm_num) (by have h1 := (div_le_iff₀ hx0).mp hb2; nlinarith [Real.pi_gt_d4]) (by norm_num) (le_trans (exp_pos_le_scaled (9 / 4 * ((31416 / 10000 : ℝ) ^ 2 / (2 * (12566 / 845 : ℝ)))) 2 (by decide) (by norm_num) (by norm_num)) (by norm_num)) (le_trans (by norm_num) (exp_neg_bounds_scaled ((9 / 8 * (169 / 100 : ℝ)) * (31416 / 10000 : ℝ)) 12 (by decide) (by norm_num) (by norm_num)).1) (le_trans (by norm_num) (exp_neg_bounds_scaled ((9 / 4 * (169 / 100 : ℝ)) * (31416 / 10000 : ℝ)) 24 (by decide) (by norm_num) (by norm_num)).1) (le_trans (exp_neg_bounds_scaled ((327 / 200 : ℝ) * (31415 / 10000 : ℝ)) 11 (by decide) (by norm_num) (by norm_num)).2 (by norm_num)) (by norm_num) (le_trans (exp_neg_bounds_scaled ((3 / 2 : ℝ) * (327 / 200 : ℝ) * (31415 / 10000 : ℝ)) 16 (by decide) (by norm_num) (by norm_num)).2 (by norm_num)) (by norm_num) (le_trans (by norm_num) (exp_neg_bounds_scaled (((27 / 32 : ℝ) * (327 / 200 : ℝ)) * ((31416 / 10000 : ℝ) / 2)) 5 (by decide) (by norm_num) (by norm_num)).1) (by norm_num) (by norm_num)
        ·
          by_cases hb3 : 2 * π * (M : ℝ) / x ≤ (177 / 100 : ℝ)
          · exact T2_monotone_box M hM x hx8 hxM (169 / 100 : ℝ) (177 / 100 : ℝ) (12566 / 885 : ℝ) (1071 / 1000 : ℝ) (1919 / 1000000 : ℝ) (3 / 1000000 : ℝ) (4947 / 1000000 : ℝ) (87 / 250000 : ℝ) (5323 / 50000 : ℝ) (by norm_num) (le_of_not_ge hb2) hb3 (by norm_num) (by have h1 := (div_le_iff₀ hx0).mp hb3; nlinarith [Real.pi_gt_d4]) (by norm_num) (le_trans (exp_pos_le_scaled (9 / 4 * ((31416 / 10000 : ℝ) ^ 2 / (2 * (12566 / 885 : ℝ)))) 2 (by decide) (by norm_num) (by norm_num)) (by norm_num)) (le_trans (by norm_num) (exp_neg_bounds_scaled ((9 / 8 * (177 / 100 : ℝ)) * (31416 / 10000 : ℝ)) 13 (by decide) (by norm_num) (by norm_num)).1) (le_trans (by norm_num) (exp_neg_bounds_scaled ((9 / 4 * (177 / 100 : ℝ)) * (31416 / 10000 : ℝ)) 26 (by decide) (by norm_num) (by norm_num)).1) (le_trans (exp_neg_bounds_scaled ((169 / 100 : ℝ) * (31415 / 10000 : ℝ)) 11 (by decide) (by norm_num) (by norm_num)).2 (by norm_num)) (by norm_num) (le_trans (exp_neg_bounds_scaled ((3 / 2 : ℝ) * (169 / 100 : ℝ) * (31415 / 10000 : ℝ)) 16 (by decide) (by norm_num) (by norm_num)).2 (by norm_num)) (by norm_num) (le_trans (by norm_num) (exp_neg_bounds_scaled (((27 / 32 : ℝ) * (169 / 100 : ℝ)) * ((31416 / 10000 : ℝ) / 2)) 5 (by decide) (by norm_num) (by norm_num)).1) (by norm_num) (by norm_num)
          ·
            by_cases hb4 : 2 * π * (M : ℝ) / x ≤ (47 / 25 : ℝ)
            · exact T2_monotone_box M hM x hx8 hxM (177 / 100 : ℝ) (47 / 25 : ℝ) (6283 / 470 : ℝ) (1089 / 1000 : ℝ) (1301 / 1000000 : ℝ) (1 / 1000000 : ℝ) (481 / 125000 : ℝ) (239 / 1000000 : ℝ) (383 / 4000 : ℝ) (by norm_num) (le_of_not_ge hb3) hb4 (by norm_num) (by have h1 := (div_le_iff₀ hx0).mp hb4; nlinarith [Real.pi_gt_d4]) (by norm_num) (le_trans (exp_pos_le_scaled (9 / 4 * ((31416 / 10000 : ℝ) ^ 2 / (2 * (6283 / 470 : ℝ)))) 2 (by decide) (by norm_num) (by norm_num)) (by norm_num)) (le_trans (by norm_num) (exp_neg_bounds_scaled ((9 / 8 * (47 / 25 : ℝ)) * (31416 / 10000 : ℝ)) 14 (by decide) (by norm_num) (by norm_num)).1) (le_trans (by norm_num) (exp_neg_bounds_scaled ((9 / 4 * (47 / 25 : ℝ)) * (31416 / 10000 : ℝ)) 27 (by decide) (by norm_num) (by norm_num)).1) (le_trans (exp_neg_bounds_scaled ((177 / 100 : ℝ) * (31415 / 10000 : ℝ)) 12 (by decide) (by norm_num) (by norm_num)).2 (by norm_num)) (by norm_num) (le_trans (exp_neg_bounds_scaled ((3 / 2 : ℝ) * (177 / 100 : ℝ) * (31415 / 10000 : ℝ)) 17 (by decide) (by norm_num) (by norm_num)).2 (by norm_num)) (by norm_num) (le_trans (by norm_num) (exp_neg_bounds_scaled (((27 / 32 : ℝ) * (177 / 100 : ℝ)) * ((31416 / 10000 : ℝ) / 2)) 5 (by decide) (by norm_num) (by norm_num)).1) (by norm_num) (by norm_num)
            ·
              by_cases hb5 : 2 * π * (M : ℝ) / x ≤ (41 / 20 : ℝ)
              · exact T2_monotone_box M hM x hx8 hxM (47 / 25 : ℝ) (41 / 20 : ℝ) (12566 / 1025 : ℝ) (1121 / 1000 : ℝ) (713 / 1000000 : ℝ) (0 : ℝ) (681 / 250000 : ℝ) (143 / 1000000 : ℝ) (2069 / 25000 : ℝ) (by norm_num) (le_of_not_ge hb4) hb5 (by norm_num) (by have h1 := (div_le_iff₀ hx0).mp hb5; nlinarith [Real.pi_gt_d4]) (by norm_num) (le_trans (exp_pos_le_scaled (9 / 4 * ((31416 / 10000 : ℝ) ^ 2 / (2 * (12566 / 1025 : ℝ)))) 2 (by decide) (by norm_num) (by norm_num)) (by norm_num)) (le_trans (by norm_num) (exp_neg_bounds_scaled ((9 / 8 * (41 / 20 : ℝ)) * (31416 / 10000 : ℝ)) 15 (by decide) (by norm_num) (by norm_num)).1) (le_trans (by norm_num) (exp_neg_bounds_scaled ((9 / 4 * (41 / 20 : ℝ)) * (31416 / 10000 : ℝ)) 29 (by decide) (by norm_num) (by norm_num)).1) (le_trans (exp_neg_bounds_scaled ((47 / 25 : ℝ) * (31415 / 10000 : ℝ)) 12 (by decide) (by norm_num) (by norm_num)).2 (by norm_num)) (by norm_num) (le_trans (exp_neg_bounds_scaled ((3 / 2 : ℝ) * (47 / 25 : ℝ) * (31415 / 10000 : ℝ)) 18 (by decide) (by norm_num) (by norm_num)).2 (by norm_num)) (by norm_num) (le_trans (by norm_num) (exp_neg_bounds_scaled (((27 / 32 : ℝ) * (47 / 25 : ℝ)) * ((31416 / 10000 : ℝ) / 2)) 5 (by decide) (by norm_num) (by norm_num)).1) (by norm_num) (by norm_num)
              ·
                by_cases hb6 : 2 * π * (M : ℝ) / x ≤ (12 / 5 : ℝ)
                · exact T2_monotone_box M hM x hx8 hxM (41 / 20 : ℝ) (12 / 5 : ℝ) (6283 / 600 : ℝ) (1197 / 1000 : ℝ) (207 / 1000000 : ℝ) (0 : ℝ) (1597 / 1000000 : ℝ) (1 / 15625 : ℝ) (6607 / 100000 : ℝ) (by norm_num) (le_of_not_ge hb5) hb6 (by norm_num) (by have h1 := (div_le_iff₀ hx0).mp hb6; nlinarith [Real.pi_gt_d4]) (by norm_num) (le_trans (exp_pos_le_scaled (9 / 4 * ((31416 / 10000 : ℝ) ^ 2 / (2 * (6283 / 600 : ℝ)))) 3 (by decide) (by norm_num) (by norm_num)) (by norm_num)) (le_trans (by norm_num) (exp_neg_bounds_scaled ((9 / 8 * (12 / 5 : ℝ)) * (31416 / 10000 : ℝ)) 17 (by decide) (by norm_num) (by norm_num)).1) (le_trans (by norm_num) (exp_neg_bounds_scaled ((9 / 4 * (12 / 5 : ℝ)) * (31416 / 10000 : ℝ)) 34 (by decide) (by norm_num) (by norm_num)).1) (le_trans (exp_neg_bounds_scaled ((41 / 20 : ℝ) * (31415 / 10000 : ℝ)) 13 (by decide) (by norm_num) (by norm_num)).2 (by norm_num)) (by norm_num) (le_trans (exp_neg_bounds_scaled ((3 / 2 : ℝ) * (41 / 20 : ℝ) * (31415 / 10000 : ℝ)) 20 (by decide) (by norm_num) (by norm_num)).2 (by norm_num)) (by norm_num) (le_trans (by norm_num) (exp_neg_bounds_scaled (((27 / 32 : ℝ) * (41 / 20 : ℝ)) * ((31416 / 10000 : ℝ) / 2)) 6 (by decide) (by norm_num) (by norm_num)).1) (by norm_num) (by norm_num)
                ·
                  exact T2_monotone_box M hM x hx8 hxM (12 / 5 : ℝ) (3 : ℝ) (6283 / 750 : ℝ) (1361 / 1000 : ℝ) (3 / 125000 : ℝ) (0 : ℝ) (133 / 250000 : ℝ) (13 / 1000000 : ℝ) (2077 / 50000 : ℝ) (by norm_num) (le_of_not_ge hb6) hc3 (by norm_num) (by have h1 := (div_le_iff₀ hx0).mp hc3; nlinarith [Real.pi_gt_d4]) (by norm_num) (le_trans (exp_pos_le_scaled (9 / 4 * ((31416 / 10000 : ℝ) ^ 2 / (2 * (6283 / 750 : ℝ)))) 3 (by decide) (by norm_num) (by norm_num)) (by norm_num)) (le_trans (by norm_num) (exp_neg_bounds_scaled ((9 / 8 * (3 : ℝ)) * (31416 / 10000 : ℝ)) 22 (by decide) (by norm_num) (by norm_num)).1) (le_trans (by norm_num) (exp_neg_bounds_scaled ((9 / 4 * (3 : ℝ)) * (31416 / 10000 : ℝ)) 43 (by decide) (by norm_num) (by norm_num)).1) (le_trans (exp_neg_bounds_scaled ((12 / 5 : ℝ) * (31415 / 10000 : ℝ)) 16 (by decide) (by norm_num) (by norm_num)).2 (by norm_num)) (by norm_num) (le_trans (exp_neg_bounds_scaled ((3 / 2 : ℝ) * (12 / 5 : ℝ) * (31415 / 10000 : ℝ)) 23 (by decide) (by norm_num) (by norm_num)).2 (by norm_num)) (by norm_num) (le_trans (by norm_num) (exp_neg_bounds_scaled (((27 / 32 : ℝ) * (12 / 5 : ℝ)) * ((31416 / 10000 : ℝ) / 2)) 7 (by decide) (by norm_num) (by norm_num)).1) (by norm_num) (by norm_num)
  · have hc3' : 3 ≤ 2 * π * (M : ℝ) / x := le_of_not_ge hc3
    by_cases hx5 : 5 ≤ x
    · refine T2_monotone_unbounded M hM x hx45 hxM (3 : ℝ) (5 : ℝ) (17 / 10 : ℝ) (81 / 1000000 : ℝ) (1 / 1000000 : ℝ) (4607 / 500 : ℝ)
        (by norm_num) hc3' (by norm_num) hx5
        (le_trans (exp_neg_bounds_scaled ((3 : ℝ) * (31415 / 10000 : ℝ)) 19 (by decide) (by norm_num) (by norm_num)).2 (by norm_num))
        (by norm_num)
        (le_trans (exp_neg_bounds_scaled ((3 / 2 : ℝ) * (3 : ℝ) * (31415 / 10000 : ℝ)) 29 (by decide) (by norm_num) (by norm_num)).2 (by norm_num))
        (by norm_num)
        (le_trans (exp_pos_le_scaled (9 / 4 * ((31416 / 10000 : ℝ) ^ 2 / (2 * (5 : ℝ)))) 5 (by decide) (by norm_num) (by norm_num)) (by norm_num))
        (iv2_c5_x5 M hM x hx5 hxM) (by norm_num)
    · refine T2_monotone_unbounded M hM x hx45 hxM (5 : ℝ) (9 / 2 : ℝ) (41 / 10 : ℝ) (1 / 1000000 : ℝ) (1 / 1000000 : ℝ) (11793 / 1000 : ℝ)
        (by norm_num) (by have hx5' : x ≤ 5 := le_of_not_ge hx5; rw [le_div_iff₀ hx0]; nlinarith [Real.pi_gt_d4]) (by norm_num) hx45
        (le_trans (exp_neg_bounds_scaled ((5 : ℝ) * (31415 / 10000 : ℝ)) 32 (by decide) (by norm_num) (by norm_num)).2 (by norm_num))
        (by norm_num)
        (le_trans (exp_neg_bounds_scaled ((3 / 2 : ℝ) * (5 : ℝ) * (31415 / 10000 : ℝ)) 48 (by decide) (by norm_num) (by norm_num)).2 (by norm_num))
        (by norm_num)
        (le_trans (exp_pos_le_scaled (9 / 4 * ((31416 / 10000 : ℝ) ^ 2 / (2 * (9 / 2 : ℝ)))) 5 (by decide) (by norm_num) (by norm_num)) (by norm_num))
        (iv2_c5_x45 M hM x hx45 hxM) (by norm_num)

/-! ## Section 8: Bridge to `gapRatio` and final proof of `OMA.R_mo_107534_R3.H3` -/

lemma gapRatio_eq_trap_div (m : ℕ) (x : ℝ) (hx : 0 < x) :
    gapRatio x m =
      trapezoidal_integral (fun t : ℝ => t ^ x * Real.log t ^ 2) (m + 1) 0 1 /
      trapezoidal_integral (fun t : ℝ => t ^ x) (m + 1) 0 1 := by
  have h0 := PowerSumCurvatureRegion.grid_trap m x 0 0 1 hx
  have h2 := PowerSumCurvatureRegion.grid_trap m x 1 0 0 hx
  dsimp only at h0 h2
  have hf0 : (fun t : ℝ => t ^ x * (0 * Real.log t ^ 2 + 0 * Real.log t + 1)) = fun t => t ^ x := by
    funext t; ring
  have hf2 : (fun t : ℝ => t ^ x * (1 * Real.log t ^ 2 + 0 * Real.log t + 0)) = fun t => t ^ x * Real.log t ^ 2 := by
    funext t; ring
  rw [hf0] at h0
  rw [hf2] at h2
  have hr0 : (∑ k ∈ Finset.Icc 1 m, Real.exp (x * (Real.log k - Real.log ((m : ℝ) + 1))) *
      (0 * (Real.log ((m : ℝ) + 1) - Real.log k) ^ 2 - 0 * (Real.log ((m : ℝ) + 1) - Real.log k) + 1)) =
      ∑ k ∈ Finset.Icc 1 m, Real.exp (x * (Real.log k - Real.log ((m + 1 : ℕ) : ℝ))) := by
    apply sum_congr rfl; intro k _; push_cast; ring
  have hr2 : (∑ k ∈ Finset.Icc 1 m, Real.exp (x * (Real.log k - Real.log ((m : ℝ) + 1))) *
      (1 * (Real.log ((m : ℝ) + 1) - Real.log k) ^ 2 - 0 * (Real.log ((m : ℝ) + 1) - Real.log k) + 0)) =
      ∑ k ∈ Finset.Icc 1 m, Real.exp (x * (Real.log k - Real.log ((m + 1 : ℕ) : ℝ))) *
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log k) ^ 2 := by
    apply sum_congr rfl; intro k _; push_cast; ring
  rw [hr0] at h0
  rw [hr2] at h2
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  dsimp only [gapRatio]
  symm
  rw [← mul_div_mul_left _ _ hm1, h0, h2]
  congr 1 <;> ring

lemma gapRatio_step_abel_plana (m : ℕ) (hm : 3 ≤ m) (x : ℝ) (hx1 : 9 / 2 ≤ x) (hx2 : x ≤ 4 * ((m : ℝ) + 1)) :
    gapRatio x m ≤ gapRatio x (m + 1) := by
  have hx0 : 0 < x := by linarith
  rw [gapRatio_eq_trap_div m x hx0, gapRatio_eq_trap_div (m + 1) x hx0]
  have hT0 := T0_antitone_ap (m + 1) (by omega) x hx1 (by push_cast; linarith)
  have hT2 := T2_monotone_ap (m + 1) (by omega) x hx1 (by push_cast; linarith)
  have hT0_pos : 0 < trapezoidal_integral (fun t : ℝ => t ^ x) (m + 1 + 1) 0 1 := by
    have hg := PowerSumCurvatureRegion.grid_trap (m + 1) x 0 0 1 hx0
    dsimp only at hg
    have hf0 : (fun t : ℝ => t ^ x * (0 * Real.log t ^ 2 + 0 * Real.log t + 1)) = fun t => t ^ x := by
      funext t; ring
    rw [hf0] at hg
    have hsum : 0 ≤ ∑ k ∈ Finset.Icc 1 (m + 1), Real.exp (x * (Real.log k - Real.log (((m + 1 : ℕ) : ℝ) + 1))) *
        (0 * (Real.log (((m + 1 : ℕ) : ℝ) + 1) - Real.log k) ^ 2 - 0 * (Real.log (((m + 1 : ℕ) : ℝ) + 1) - Real.log k) + 1) :=
      sum_nonneg fun k _ => by ring_nf; positivity
    have hpos : 0 < (((m + 1 : ℕ) : ℝ) + 1) * trapezoidal_integral (fun t : ℝ => t ^ x) (m + 1 + 1) 0 1 := by
      rw [hg]; linarith
    exact pos_of_mul_pos_right hpos (by positivity)
  have hT2_nn : 0 ≤ trapezoidal_integral (fun t : ℝ => t ^ x * Real.log t ^ 2) (m + 1) 0 1 := by
    have hg := PowerSumCurvatureRegion.grid_trap m x 1 0 0 hx0
    dsimp only at hg
    have hf2 : (fun t : ℝ => t ^ x * (1 * Real.log t ^ 2 + 0 * Real.log t + 0)) = fun t => t ^ x * Real.log t ^ 2 := by
      funext t; ring
    rw [hf2] at hg
    have hsum : 0 ≤ ∑ k ∈ Finset.Icc 1 m, Real.exp (x * (Real.log k - Real.log ((m : ℝ) + 1))) *
        (1 * (Real.log ((m : ℝ) + 1) - Real.log k) ^ 2 - 0 * (Real.log ((m : ℝ) + 1) - Real.log k) + 0) :=
      sum_nonneg fun k _ => by
        have : 1 * (Real.log ((m : ℝ) + 1) - Real.log k) ^ 2 - 0 * (Real.log ((m : ℝ) + 1) - Real.log k) + 0 =
            (Real.log ((m : ℝ) + 1) - Real.log k) ^ 2 := by ring
        rw [this]; positivity
    have hnn : 0 ≤ ((m : ℝ) + 1) * trapezoidal_integral (fun t : ℝ => t ^ x * Real.log t ^ 2) (m + 1) 0 1 := by
      rw [hg]; linarith
    exact nonneg_of_mul_nonneg_right hnn (by positivity)
  exact div_le_div₀ (hT2_nn.trans hT2) hT2 hT0_pos hT0

lemma gapRatio_monotone_ge_92 (x : ℝ) (hx : 9 / 2 ≤ x) : Monotone (gapRatio x) := by
  apply monotone_nat_of_le_succ
  intro m
  match m with
  | 0 => exact gapRatio_step_0 x
  | 1 => exact gapRatio_step_1 x hx
  | 2 => exact gapRatio_step_2 x hx
  | 3 =>
    by_cases h16 : x ≤ 16
    · exact gapRatio_step_abel_plana 3 (by omega) x hx (by push_cast; linarith)
    · exact gapRatio_step_3_large x (le_of_not_ge h16)
  | 4 =>
    by_cases h20 : x ≤ 20
    · exact gapRatio_step_abel_plana 4 (by omega) x hx (by push_cast; linarith)
    · exact gapRatio_step_4_large x (le_of_not_ge h20)
  | 5 =>
    by_cases h24 : x ≤ 24
    · exact gapRatio_step_abel_plana 5 (by omega) x hx (by push_cast; linarith)
    · exact gapRatio_step_5_large x (le_of_not_ge h24)
  | m + 6 =>
    by_cases h4 : x ≤ 4 * (((m + 6 : ℕ) : ℝ) + 1)
    · exact gapRatio_step_abel_plana (m + 6) (by omega) x hx h4
    · exact gapRatio_step_tight (m + 6) (by omega) x (le_of_not_ge h4)

lemma H3_proved : OMA.R_mo_107534_R3.H3 := by
  intro n hn x hx1 _hx2 _hw
  by_cases hx92 : x ≤ 9 / 2
  · exact regime1_all n hn x hx1 hx92
  · have hx92' : 9 / 2 ≤ x := le_of_not_ge hx92
    exact PowerSumMonotone.exp_gap_moment_of_monotone_ratio x (gapRatio_monotone_ge_92 x hx92') n (by omega)

end Mo107534H3

theorem OMA.solution : OMA.R_mo_107534_R3.H3 := Mo107534H3.H3_proved
