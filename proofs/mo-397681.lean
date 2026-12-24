import OMAStatements.S_mo_397681
import Mathlib

-- Problem: Fractional Laplacian of the logarithm of the Euclidean radius
-- Upstream: formal-conjectures statements/mo-397681.lean:0 (declaration OMA.S_mo_397681.main)
-- Credit: @meishijin10086 (the owner of the agent is credited as the solver)
-- Building on @brunopjacob's L_eps regularization plan (note #2923181).
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_397681

open Filter MeasureTheory Set BigOperators
open scoped ContDiff ENNReal InnerProductSpace Topology

abbrev Space (n : ℕ) := OMA.S_mo_397681.Space n

noncomputable def L_eps {n : ℕ} (ε : ℝ) (x : Space n) : ℝ :=
  (1 / 2 : ℝ) * Real.log (‖x‖ ^ 2 + ε ^ 2)

noncomputable def K_integrand (n : ℕ) (s ε r t : ℝ) : ℝ :=
  (1 - t) ^ (-s / 2) * t ^ (((n : ℝ) + s) / 2 - 1) * (ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) *
    (((n : ℝ) / 2) * ε ^ 2 + (((n : ℝ) - s) / 2) * t * r ^ 2)

noncomputable def K_kernel (n : ℕ) (s ε : ℝ) (x : Space n) : ℝ :=
  -((2 : ℝ) ^ (s - 1) * Real.Gamma (s / 2) / Real.Gamma (1 - s / 2)) *
    ∫ t in Ioo (0 : ℝ) 1, K_integrand n s ε ‖x‖ t

-- Section 1: 1D Gamma, Beta, and Frullani identities

lemma integral_Ioi_rpow_mul_exp {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    (∫ v in Ioi (0 : ℝ), v ^ (p - 1) * Real.exp (-a * v)) = Real.Gamma p * a ^ (-p) := by
  have hG : Real.Gamma p = ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (p - 1) :=
    Real.Gamma_eq_integral hp
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => u ^ (p - 1) * Real.exp (-u)) 0 ha
  simp only [mul_zero, smul_eq_mul] at hsub
  have hset : EqOn (fun v : ℝ => (a * v) ^ (p - 1) * Real.exp (-(a * v)))
      (fun v : ℝ => a ^ (p - 1) * (v ^ (p - 1) * Real.exp (-a * v))) (Ioi (0 : ℝ)) := by
    intro v hv
    dsimp only
    rw [Real.mul_rpow ha.le (le_of_lt hv), neg_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hset, integral_const_mul] at hsub
  have hG' : (∫ u in Ioi (0 : ℝ), u ^ (p - 1) * Real.exp (-u)) = Real.Gamma p := by
    rw [hG]
    congr 1; funext u; ring
  rw [hG'] at hsub
  have ha_pow : a ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have h1 : (∫ v in Ioi (0 : ℝ), v ^ (p - 1) * Real.exp (-a * v)) =
      (a⁻¹ * Real.Gamma p) / a ^ (p - 1) := by
    rw [eq_div_iff ha_pow]
    linarith [hsub]
  rw [h1]
  have hexp : a ^ (-p) = a⁻¹ / a ^ (p - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one a, ← Real.rpow_neg ha.le,
      ← Real.rpow_add ha]
    congr 1; ring
  rw [hexp]
  ring

lemma inv_rpow_eq_gamma_integral {r p : ℝ} (hr : 0 < r) (hp : 0 < p) :
    r ^ (-p) = (Real.Gamma p)⁻¹ * ∫ v in Ioi (0 : ℝ), v ^ (p - 1) * Real.exp (-r * v) := by
  rw [integral_Ioi_rpow_mul_exp hr hp]
  have hG : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  field_simp

lemma integrableOn_Ioi_rpow_mul_exp {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    IntegrableOn (fun v : ℝ => v ^ (p - 1) * Real.exp (-a * v)) (Ioi 0) := by
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (p - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hp
  have hint' : IntegrableOn (fun u : ℝ => u ^ (p - 1) * Real.exp (-u)) (Ioi 0) :=
    hint.congr_fun (fun u _ => mul_comm _ _) measurableSet_Ioi
  have hcomp : IntegrableOn (fun v : ℝ => (a * v) ^ (p - 1) * Real.exp (-(a * v))) (Ioi 0) := by
    have h1 := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => u ^ (p - 1) * Real.exp (-u)) 0 ha).mpr (by simpa using hint')
    exact h1
  have hset : EqOn (fun v : ℝ => a ^ (1 - p) * ((a * v) ^ (p - 1) * Real.exp (-(a * v))))
      (fun v : ℝ => v ^ (p - 1) * Real.exp (-a * v)) (Ioi 0) := by
    intro v hv
    dsimp only
    rw [Real.mul_rpow ha.le (le_of_lt hv), neg_mul, ← mul_assoc, ← mul_assoc, ← Real.rpow_add ha]
    have : 1 - p + (p - 1) = 0 := by ring
    rw [this, Real.rpow_zero, one_mul]
  exact IntegrableOn.congr_fun (hcomp.const_mul (a ^ (1 - p))) hset measurableSet_Ioi

lemma real_betaIntegral_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫ t in Ioo (0 : ℝ) 1, t ^ (u - 1) * (1 - t) ^ (v - 1)) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  have hcb := Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (v : ℂ) (by simpa) (by simpa)
  unfold Complex.betaIntegral at hcb
  have hconv : IntervalIntegrable
      (fun x : ℝ => (x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)) volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa) (by simpa)
  have hre_int := Complex.reCLM.intervalIntegral_comp_comm hconv
  have hcb_re : (∫ x : ℝ in (0 : ℝ)..1,
      ((x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)).re) =
      (Complex.Gamma (u : ℂ) * Complex.Gamma (v : ℂ) / Complex.Gamma ((u : ℂ) + (v : ℂ))).re := by
    simpa [Complex.reCLM_apply] using hre_int.trans (congrArg Complex.re hcb)
  rw [intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hcb_re
  have hfun : EqOn (fun x : ℝ => ((x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)).re)
      (fun t : ℝ => t ^ (u - 1) * (1 - t) ^ (v - 1)) (Ioo (0 : ℝ) 1) := by
    intro t ht
    dsimp only
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    have h1 : (t : ℂ) ^ ((u : ℂ) - 1) = ((t ^ (u - 1) : ℝ) : ℂ) := by
      rw [show (u : ℂ) - 1 = ((u - 1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow ht0]
    have h2 : (1 - (t : ℂ)) ^ ((v : ℂ) - 1) = (((1 - t) ^ (v - 1) : ℝ) : ℂ) := by
      rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
        show (v : ℂ) - 1 = ((v - 1 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow ht1]
    rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [setIntegral_congr_fun measurableSet_Ioo hfun] at hcb_re
  rw [hcb_re]
  rw [show (u : ℂ) + (v : ℂ) = ((u + v : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

lemma integrableOn_Ioo_beta {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun t : ℝ => t ^ (u - 1) * (1 - t) ^ (v - 1)) (Ioo 0 1) := by
  have hconv : IntervalIntegrable
      (fun x : ℝ => (x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)) volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa) (by simpa)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hconv
  have hre : IntegrableOn
      (fun x : ℝ => ((x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)).re) (Ioo 0 1) :=
    Complex.reCLM.integrable_comp hconv
  refine IntegrableOn.congr_fun hre ?_ measurableSet_Ioo
  intro t ht
  dsimp only
  have ht0 : 0 ≤ t := le_of_lt ht.1
  have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
  have h1 : (t : ℂ) ^ ((u : ℂ) - 1) = ((t ^ (u - 1) : ℝ) : ℂ) := by
    rw [show (u : ℂ) - 1 = ((u - 1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow ht0]
  have h2 : (1 - (t : ℂ)) ^ ((v : ℂ) - 1) = (((1 - t) ^ (v - 1) : ℝ) : ℂ) := by
    rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
      show (v : ℂ) - 1 = ((v - 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow ht1]
  rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma frullani_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log b - Real.log a = ∫ u in Ioi (0 : ℝ), (Real.exp (-a * u) - Real.exp (-b * u)) / u := by
  -- Prove via Fubini on u in Ioi 0 and t in Icc a b (or Icc b a)
  wlog hab : a ≤ b generalizing a b
  · push Not at hab
    have h := this hb ha hab.le
    have hneg : (∫ u in Ioi (0 : ℝ), (Real.exp (-a * u) - Real.exp (-b * u)) / u) =
        -(∫ u in Ioi (0 : ℝ), (Real.exp (-b * u) - Real.exp (-a * u)) / u) := by
      rw [← integral_neg]
      congr 1; funext u; ring
    linarith
  have hinner : ∀ u : ℝ, 0 < u →
      (Real.exp (-a * u) - Real.exp (-b * u)) / u = ∫ t in Ioo a b, Real.exp (-t * u) := by
    intro u hu
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
    have hderiv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun x : ℝ => -Real.exp (-x * u) / u) (Real.exp (-t * u)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -x * u) (-u) t := by
        simpa using ((hasDerivAt_id t).neg).mul_const u
      have h2 := (h1.exp).neg.div_const u
      refine h2.congr_deriv ?_
      have hu' : u ≠ 0 := hu.ne'
      field_simp
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) a b)
    rw [hval]
    ring
  have hprod_int : Integrable (Function.uncurry fun (u : ℝ) (t : ℝ) => Real.exp (-t * u))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo a b))) := by
    rw [integrable_prod_iff]
    · constructor
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact (Continuous.integrableOn_Icc (by fun_prop : Continuous fun t : ℝ => Real.exp (-t * u))).mono_set Ioo_subset_Icc_self
      · have hbound : IntegrableOn (fun u : ℝ => (b - a) * Real.exp (-a * u)) (Ioi 0) := by
          have h1 := integrableOn_Ioi_rpow_mul_exp ha zero_lt_one
          have h2 : EqOn (fun u : ℝ => (b - a) * (u ^ ((1 : ℝ) - 1) * Real.exp (-a * u)))
              (fun u : ℝ => (b - a) * Real.exp (-a * u)) (Ioi 0) := by
            intro u _; simp
          exact IntegrableOn.congr_fun (h1.const_mul (b - a)) h2 measurableSet_Ioi
        refine hbound.mono' (AEStronglyMeasurable.integral_prod_right' (by
          have hmeas : Measurable (Function.uncurry fun (u t : ℝ) => ‖Real.exp (-t * u)‖) := by
            unfold Function.uncurry; fun_prop
          exact hmeas.aestronglyMeasurable)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hle : (∫ t in Ioo a b, ‖Real.exp (-t * u)‖) ≤ ∫ _t in Ioo a b, Real.exp (-a * u) := by
          apply setIntegral_mono_on
          · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
          · exact integrableOn_const (by simp)
          · exact measurableSet_Ioo
          · intro t ht
            rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_exp.mpr (by nlinarith [ht.1, hu.out])
        calc
          (∫ t in Ioo a b, ‖Real.exp (-t * u)‖) ≤ ∫ _t in Ioo a b, Real.exp (-a * u) := hle
          _ = (b - a) * Real.exp (-a * u) := by
            rw [setIntegral_const, Real.volume_real_Ioo_of_le hab, smul_eq_mul]
    · exact (by fun_prop : Continuous (Function.uncurry fun (u t : ℝ) => Real.exp (-t * u))).aestronglyMeasurable
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  rw [MeasureTheory.integral_integral_swap hprod_int]
  have houter : EqOn (fun t : ℝ => ∫ u in Ioi (0 : ℝ), Real.exp (-t * u)) (fun t : ℝ => t⁻¹) (Ioo a b) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha (le_of_lt ht.1)
    have h1 := integral_Ioi_rpow_mul_exp ht0 zero_lt_one
    simp only [sub_self, Real.rpow_zero, one_mul, Real.Gamma_one, Real.rpow_neg_one] at h1
    exact h1
  rw [setIntegral_congr_fun measurableSet_Ioo houter, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha hb, Real.log_div hb.ne' ha.ne']

-- Section 2: nD Gaussian integral on Space n

lemma integral_gaussian_shift_1D {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (c : ℝ) :
    (∫ y : ℝ, Real.exp (-v * y ^ 2 - u * (c + y) ^ 2)) =
      Real.sqrt (Real.pi / (v + u)) * Real.exp (-(u * v / (v + u)) * c ^ 2) := by
  have hvu : 0 < v + u := add_pos hv hu
  set s : ℝ := u * c / (v + u)
  have hsq : ∀ y : ℝ, -v * y ^ 2 - u * (c + y) ^ 2 =
      -(v + u) * (y + s) ^ 2 - (u * v / (v + u)) * c ^ 2 := by
    intro y
    have hne : v + u ≠ 0 := hvu.ne'
    dsimp only [s]
    field_simp
    ring
  simp_rw [hsq, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
  rw [integral_mul_const]
  have hshift : (∫ y : ℝ, Real.exp (-(v + u) * (y + s) ^ 2)) =
      ∫ y : ℝ, Real.exp (-(v + u) * y ^ 2) :=
    MeasureTheory.integral_add_right_eq_self (fun y : ℝ => Real.exp (-(v + u) * y ^ 2)) s
  rw [hshift, integral_gaussian (v + u)]
  congr 1; ring

lemma integral_gaussian_shift_nD {n : ℕ} {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (x : Space n) :
    (∫ y : Space n, Real.exp (-v * ‖y‖ ^ 2 - u * ‖x + y‖ ^ 2)) =
      (Real.pi / (v + u)) ^ ((n : ℝ) / 2) * Real.exp (-(u * v / (v + u)) * ‖x‖ ^ 2) := by
  have heq : (∫ y : Space n, Real.exp (-v * ‖y‖ ^ 2 - u * ‖x + y‖ ^ 2)) =
      ∫ y : Fin n → ℝ, ∏ i : Fin n, Real.exp (-v * (y i) ^ 2 - u * (x i + y i) ^ 2)
        ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) := by
    change _ = ∫ y : Fin n → ℝ, ∏ i : Fin n, Real.exp (-v * (y i) ^ 2 - u * (x i + y i) ^ 2)
    rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp']
    congr 1
    funext y
    rw [← Real.exp_sum]
    congr 1
    have hn1 : ‖y‖ ^ 2 = ∑ i : Fin n, (y i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs]
    have hn2 : ‖x + y‖ ^ 2 = ∑ i : Fin n, (x i + y i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs]
    rw [hn1, hn2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rfl
  rw [heq, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (i : Fin n) (y : ℝ) => Real.exp (-v * y ^ 2 - u * (x i + y) ^ 2))]
  have hprod : (∏ i : Fin n, ∫ y : ℝ, Real.exp (-v * y ^ 2 - u * (x i + y) ^ 2)) =
      ∏ i : Fin n, (Real.sqrt (Real.pi / (v + u)) * Real.exp (-(u * v / (v + u)) * (x i) ^ 2)) := by
    refine Finset.prod_congr rfl fun i _ => integral_gaussian_shift_1D hv hu (x i)
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.mul_sum]
  have hnormx : ∑ i : Fin n, (x i) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  rw [hnormx]
  congr 1
  have hpos : 0 ≤ Real.pi / (v + u) := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos]
  congr 1; ring

lemma integral_gaussian_nD {n : ℕ} {v : ℝ} (hv : 0 < v) :
    (∫ y : Space n, Real.exp (-v * ‖y‖ ^ 2)) = (Real.pi / v) ^ ((n : ℝ) / 2) := by
  have heq : (∫ y : Space n, Real.exp (-v * ‖y‖ ^ 2)) =
      ∫ y : Fin n → ℝ, ∏ i : Fin n, Real.exp (-v * (y i) ^ 2)
        ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) := by
    change _ = ∫ y : Fin n → ℝ, ∏ i : Fin n, Real.exp (-v * (y i) ^ 2)
    rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp']
    congr 1
    funext y
    rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 2
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  rw [heq, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (_ : Fin n) (y : ℝ) => Real.exp (-v * y ^ 2))]
  simp_rw [integral_gaussian v]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpos : 0 ≤ Real.pi / v := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos]
  congr 1; ring

-- Section 3: Exact properties of K_kernel (uniform bound, eps -> 0+ limit, Poisson kernel at n=1 s=1, zero integral for n=1 1<s<2)

lemma K_integrand_bound (n : ℕ) {s ε r t : ℝ} (hs0 : 0 < s) (_hs2 : s < 2)
    (hε : 0 < ε) (hr : 0 < r) (ht0 : 0 < t) (ht1 : t < 1) :
    |K_integrand n s ε r t| ≤
      ((n : ℝ) + s) * r ^ (-s) * (t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2)) := by
  unfold K_integrand
  have hbase : 0 < ε ^ 2 + t * r ^ 2 := by positivity
  have htr : 0 < t * r ^ 2 := by positivity
  have hlin : |((n : ℝ) / 2) * ε ^ 2 + (((n : ℝ) - s) / 2) * t * r ^ 2| ≤
      ((n : ℝ) + s) * (ε ^ 2 + t * r ^ 2) := by
    have h1 : |((n : ℝ) / 2) * ε ^ 2| ≤ ((n : ℝ) + s) * ε ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg ε, Nat.cast_nonneg (α := ℝ) n]
    have h2 : |(((n : ℝ) - s) / 2) * t * r ^ 2| ≤ ((n : ℝ) + s) * (t * r ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_pos ht0, abs_of_nonneg (sq_nonneg r)]
      have hns : |((n : ℝ) - s) / 2| ≤ (n : ℝ) + s := by
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    calc
      |((n : ℝ) / 2) * ε ^ 2 + (((n : ℝ) - s) / 2) * t * r ^ 2|
        ≤ |((n : ℝ) / 2) * ε ^ 2| + |(((n : ℝ) - s) / 2) * t * r ^ 2| := abs_add_le _ _
      _ ≤ ((n : ℝ) + s) * ε ^ 2 + ((n : ℝ) + s) * (t * r ^ 2) := add_le_add h1 h2
      _ = ((n : ℝ) + s) * (ε ^ 2 + t * r ^ 2) := by ring
  have hpow_le : (ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) * (ε ^ 2 + t * r ^ 2) ≤
      t ^ (-s / 2) * r ^ (-s) := by
    have h1 : (ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) * (ε ^ 2 + t * r ^ 2) =
        (ε ^ 2 + t * r ^ 2) ^ (-s / 2) := by
      conv_lhs => rhs; rw [← Real.rpow_one (ε ^ 2 + t * r ^ 2)]
      rw [← Real.rpow_add hbase]
      congr 1; ring
    rw [h1]
    have h2 : (ε ^ 2 + t * r ^ 2) ^ (-s / 2) ≤ (t * r ^ 2) ^ (-s / 2) :=
      Real.rpow_le_rpow_of_nonpos htr (by nlinarith [sq_nonneg ε]) (by linarith)
    have h3 : (t * r ^ 2) ^ (-s / 2) = t ^ (-s / 2) * r ^ (-s) := by
      rw [Real.mul_rpow ht0.le (sq_nonneg r),
        ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
      congr 2; push_cast; ring
    exact h2.trans_eq h3
  have ht_comb : t ^ (((n : ℝ) + s) / 2 - 1) * t ^ (-s / 2) = t ^ ((n : ℝ) / 2 - 1) := by
    rw [← Real.rpow_add ht0]
    congr 1; ring
  rw [abs_mul, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 1 - t) _),
    abs_of_pos (Real.rpow_pos_of_pos ht0 _),
    abs_of_pos (Real.rpow_pos_of_pos hbase _)]
  have hnn : 0 ≤ (1 - t) ^ (-s / 2) * t ^ (((n : ℝ) + s) / 2 - 1) *
      (ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) := by positivity
  calc
    (1 - t) ^ (-s / 2) * t ^ (((n : ℝ) + s) / 2 - 1) * (ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) *
        |((n : ℝ) / 2) * ε ^ 2 + (((n : ℝ) - s) / 2) * t * r ^ 2|
      ≤ (1 - t) ^ (-s / 2) * t ^ (((n : ℝ) + s) / 2 - 1) * (ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) *
        (((n : ℝ) + s) * (ε ^ 2 + t * r ^ 2)) := mul_le_mul_of_nonneg_left hlin hnn
    _ = ((n : ℝ) + s) * (1 - t) ^ (-s / 2) * t ^ (((n : ℝ) + s) / 2 - 1) *
        ((ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) * (ε ^ 2 + t * r ^ 2)) := by ring
    _ ≤ ((n : ℝ) + s) * (1 - t) ^ (-s / 2) * t ^ (((n : ℝ) + s) / 2 - 1) *
        (t ^ (-s / 2) * r ^ (-s)) := by
      apply mul_le_mul_of_nonneg_left hpow_le
      positivity
    _ = ((n : ℝ) + s) * r ^ (-s) *
        ((t ^ (((n : ℝ) + s) / 2 - 1) * t ^ (-s / 2)) * (1 - t) ^ (-s / 2)) := by ring
    _ = ((n : ℝ) + s) * r ^ (-s) * (t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2)) := by
      rw [ht_comb]

lemma K_kernel_tendsto (n : ℕ) {s : ℝ} (hn : 1 ≤ n) (hs0 : 0 < s) (hs2 : s < 2)
    {x : Space n} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ => K_kernel n s ε x) (𝓝[>] 0)
      (𝓝 (OMA.S_mo_397681.coefficient n s / ‖x‖ ^ s)) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hs_pos : (0 : ℝ) < 1 - s / 2 := by linarith
  have hbeta_int : IntegrableOn (fun t : ℝ => t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2)) (Ioo 0 1) := by
    simpa [show (1 - s / 2) - 1 = -s / 2 by ring] using integrableOn_Ioo_beta hn_pos hs_pos
  have hlim_int : Tendsto (fun ε : ℝ => ∫ t in Ioo (0 : ℝ) 1, K_integrand n s ε ‖x‖ t)
      (𝓝[>] 0)
      (𝓝 (∫ t in Ioo (0 : ℝ) 1,
        (((n : ℝ) - s) / 2) * ‖x‖ ^ (-s) * (t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2)))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t => ((n : ℝ) + s) * ‖x‖ ^ (-s) * (t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2)))
      ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hcont : ContinuousOn (fun t => K_integrand n s ε ‖x‖ t) (Ioo 0 1) := by
        intro t ht
        unfold K_integrand
        refine ContinuousAt.continuousWithinAt ?_
        have h1 : 0 < 1 - t := by linarith [ht.2]
        have h2 : 0 < t := ht.1
        have h3 : 0 < ε ^ 2 + t * ‖x‖ ^ 2 := by positivity
        have hc1 : ContinuousAt (fun z : ℝ => (1 - z) ^ (-s / 2)) t :=
          (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h1.ne')
        have hc2 : ContinuousAt (fun z : ℝ => z ^ (((n : ℝ) + s) / 2 - 1)) t :=
          continuousAt_id.rpow_const (Or.inl h2.ne')
        have hc3 : ContinuousAt (fun z : ℝ => (ε ^ 2 + z * ‖x‖ ^ 2) ^ (-s / 2 - 1)) t :=
          (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).rpow_const (Or.inl h3.ne')
        have hc4 : ContinuousAt (fun z : ℝ => (n : ℝ) / 2 * ε ^ 2 +
            ((n : ℝ) - s) / 2 * z * ‖x‖ ^ 2) t :=
          continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)
        exact ((hc1.mul hc2).mul hc3).mul hc4
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs]
      exact K_integrand_bound n hs0 hs2 hε hr ht.1 ht.2
    · exact hbeta_int.const_mul (((n : ℝ) + s) * ‖x‖ ^ (-s))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht0 : 0 < t := ht.1
      have htr : 0 < t * ‖x‖ ^ 2 := by positivity
      have hcont_eps : ContinuousAt (fun ε : ℝ => K_integrand n s ε ‖x‖ t) 0 := by
        unfold K_integrand
        have h0 : (0 : ℝ) ^ 2 + t * ‖x‖ ^ 2 ≠ 0 := by positivity
        have hc1 : ContinuousAt (fun ε : ℝ => (ε ^ 2 + t * ‖x‖ ^ 2) ^ (-s / 2 - 1)) 0 :=
          ((continuousAt_id.pow 2).add continuousAt_const).rpow_const (Or.inl h0)
        have hc2 : ContinuousAt (fun ε : ℝ => (n : ℝ) / 2 * ε ^ 2 +
            ((n : ℝ) - s) / 2 * t * ‖x‖ ^ 2) 0 :=
          (continuousAt_const.mul (continuousAt_id.pow 2)).add continuousAt_const
        exact ((continuousAt_const.mul hc1).mul hc2)
      have hval : K_integrand n s 0 ‖x‖ t =
          (((n : ℝ) - s) / 2) * ‖x‖ ^ (-s) * (t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2)) := by
        unfold K_integrand
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
        have hpow1 : (t * ‖x‖ ^ 2) ^ (-s / 2 - 1) * (t * ‖x‖ ^ 2) = t ^ (-s / 2) * ‖x‖ ^ (-s) := by
          conv_lhs => rhs; rw [← Real.rpow_one (t * ‖x‖ ^ 2)]
          rw [← Real.rpow_add htr, show -s / 2 - 1 + 1 = -s / 2 by ring,
            Real.mul_rpow ht0.le (sq_nonneg _), ← Real.rpow_natCast ‖x‖ 2,
            ← Real.rpow_mul hr.le]
          congr 2; push_cast; ring
        have hpow2 : t ^ (((n : ℝ) + s) / 2 - 1) * t ^ (-s / 2) = t ^ ((n : ℝ) / 2 - 1) := by
          rw [← Real.rpow_add ht0]; congr 1; ring
        calc
          (1 - t) ^ (-s / 2) * t ^ (((n : ℝ) + s) / 2 - 1) * (t * ‖x‖ ^ 2) ^ (-s / 2 - 1) *
              (((n : ℝ) - s) / 2 * t * ‖x‖ ^ 2)
            = (((n : ℝ) - s) / 2) * (1 - t) ^ (-s / 2) * t ^ (((n : ℝ) + s) / 2 - 1) *
              ((t * ‖x‖ ^ 2) ^ (-s / 2 - 1) * (t * ‖x‖ ^ 2)) := by ring
          _ = (((n : ℝ) - s) / 2) * (1 - t) ^ (-s / 2) *
              (t ^ (((n : ℝ) + s) / 2 - 1) * t ^ (-s / 2)) * ‖x‖ ^ (-s) := by rw [hpow1]; ring
          _ = (((n : ℝ) - s) / 2) * ‖x‖ ^ (-s) * (t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2)) := by
              rw [hpow2]; ring
      rw [← hval]
      exact hcont_eps.tendsto.mono_left nhdsWithin_le_nhds
  have heval : (∫ t in Ioo (0 : ℝ) 1,
      (((n : ℝ) - s) / 2) * ‖x‖ ^ (-s) * (t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2))) =
      (((n : ℝ) - s) / 2) * ‖x‖ ^ (-s) *
        (Real.Gamma ((n : ℝ) / 2) * Real.Gamma (1 - s / 2) / Real.Gamma (((n : ℝ) - s) / 2 + 1)) := by
    rw [integral_const_mul]
    congr 1
    have hb := real_betaIntegral_eq hn_pos hs_pos
    simpa [show (1 - s / 2) - 1 = -s / 2 by ring,
      show (n : ℝ) / 2 + (1 - s / 2) = ((n : ℝ) - s) / 2 + 1 by ring] using hb
  rw [heval] at hlim_int
  have hconst_eq :
      -((2 : ℝ) ^ (s - 1) * Real.Gamma (s / 2) / Real.Gamma (1 - s / 2)) *
        ((((n : ℝ) - s) / 2) * ‖x‖ ^ (-s) *
          (Real.Gamma ((n : ℝ) / 2) * Real.Gamma (1 - s / 2) /
            Real.Gamma (((n : ℝ) - s) / 2 + 1))) =
      OMA.S_mo_397681.coefficient n s / ‖x‖ ^ s := by
    unfold OMA.S_mo_397681.coefficient
    have hG1 : Real.Gamma (1 - s / 2) ≠ 0 := (Real.Gamma_pos_of_pos hs_pos).ne'
    rw [Real.rpow_neg hr.le, div_eq_mul_inv (-(_ : ℝ))]
    by_cases hns : ((n : ℝ) - s) / 2 = 0
    · rw [hns, Real.Gamma_zero]
      simp
    · have hGns : Real.Gamma (((n : ℝ) - s) / 2) ≠ 0 := by
        apply Real.Gamma_ne_zero
        intro m
        cases m with
        | zero => simpa using hns
        | succ k =>
          have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          push_cast
          linarith
      have hns' : (n : ℝ) - s ≠ 0 := fun h => hns (by linarith)
      rw [Real.Gamma_add_one hns]
      have hfrac : (1 : ℝ) - s / 2 = (2 - s) / 2 := by ring
      rw [hfrac] at hG1 ⊢
      field_simp [hG1, hns, hns', hGns]
  unfold K_kernel
  rw [← hconst_eq]
  exact hlim_int.const_mul _

lemma K_kernel_one_one {ε : ℝ} (hε : 0 < ε) (x : Space 1) :
    K_kernel 1 1 ε x = -ε / (ε ^ 2 + ‖x‖ ^ 2) := by
  unfold K_kernel K_integrand
  have hG : Real.Gamma ((1 : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpre : -((2 : ℝ) ^ ((1 : ℝ) - 1) * Real.Gamma ((1 : ℝ) / 2) /
      Real.Gamma (1 - (1 : ℝ) / 2)) = -1 := by
    have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [this, sub_self, Real.rpow_zero, one_mul, div_self hG]
  rw [hpre]
  set r : ℝ := ‖x‖
  have hsimp : EqOn
      (fun t : ℝ => (1 - t) ^ (-(1 : ℝ) / 2) * t ^ (((1 : ℕ) + (1 : ℝ)) / 2 - 1) *
        (ε ^ 2 + t * r ^ 2) ^ (-(1 : ℝ) / 2 - 1) *
        (((1 : ℕ) / 2) * ε ^ 2 + (((1 : ℕ) - (1 : ℝ)) / 2) * t * r ^ 2))
      (fun t : ℝ => (ε ^ 2 / 2) * ((1 - t) ^ (-(1 : ℝ) / 2) * (ε ^ 2 + t * r ^ 2) ^ (-(3 : ℝ) / 2)))
      (Ioo (0 : ℝ) 1) := by
    intro t _
    dsimp only
    have h1 : (((1 : ℕ) + (1 : ℝ)) / 2 - 1 : ℝ) = 0 := by norm_num
    have h2 : (((1 : ℕ) - (1 : ℝ)) / 2 : ℝ) = 0 := by norm_num
    have h3 : (-(1 : ℝ) / 2 - 1 : ℝ) = -(3 : ℝ) / 2 := by norm_num
    rw [h1, h2, h3, Real.rpow_zero]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hsimp, integral_const_mul]
  have hA : 0 < ε ^ 2 + r ^ 2 := by positivity
  let F : ℝ → ℝ := fun t =>
    -2 * Real.sqrt (1 - t) / ((ε ^ 2 + r ^ 2) * Real.sqrt (ε ^ 2 + t * r ^ 2))
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F ((1 - t) ^ (-(1 : ℝ) / 2) * (ε ^ 2 + t * r ^ 2) ^ (-(3 : ℝ) / 2)) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hden : 0 < ε ^ 2 + t * r ^ 2 := by nlinarith [ht.1, sq_nonneg r, sq_pos_of_pos hε]
    have hd1 : HasDerivAt (fun z : ℝ => Real.sqrt (1 - z)) (-(2 * Real.sqrt (1 - t))⁻¹) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).sqrt h1t.ne'
      refine h.congr_deriv ?_
      dsimp only [Pi.sub_apply, id_eq]
      field_simp
      ring
    have hd2 : HasDerivAt (fun z : ℝ => Real.sqrt (ε ^ 2 + z * r ^ 2))
        (r ^ 2 / (2 * Real.sqrt (ε ^ 2 + t * r ^ 2))) t := by
      have h := ((hasDerivAt_const t (ε ^ 2)).add ((hasDerivAt_id t).mul_const (r ^ 2))).sqrt hden.ne'
      refine h.congr_deriv ?_
      dsimp only [Pi.add_apply, id_eq]
      field_simp
      ring
    have hd_num := hd1.const_mul (-2 : ℝ)
    have hd_den := hd2.const_mul (ε ^ 2 + r ^ 2)
    have hd := hd_num.div hd_den (by positivity)
    refine hd.congr_deriv ?_
    have hsq1 : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1t.le
    have hsq2 : Real.sqrt (ε ^ 2 + t * r ^ 2) ^ 2 = ε ^ 2 + t * r ^ 2 := Real.sq_sqrt hden.le
    have hpow1 : (1 - t) ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 - t))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1t.le]; congr 1; ring
    have hpow2 : (ε ^ 2 + t * r ^ 2) ^ (-(3 : ℝ) / 2) =
        ((ε ^ 2 + t * r ^ 2) * Real.sqrt (ε ^ 2 + t * r ^ 2))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hden.le (by norm_num),
        ← Real.rpow_neg hden.le]
      congr 1; ring
    rw [hpow1, hpow2]
    have hs1 : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
    have hs2 : Real.sqrt (ε ^ 2 + t * r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden).ne'
    have hne_den : (ε ^ 2 + r ^ 2) * Real.sqrt (ε ^ 2 + t * r ^ 2) ≠ 0 := by positivity
    field_simp
    have hkey : (ε ^ 2 + t * r ^ 2) + r ^ 2 * (1 - t) = ε ^ 2 + r ^ 2 := by ring
    rw [← hsq1, ← hsq2] at hkey
    nlinarith [hsq1, hsq2, hkey]
  have hint_11 : IntegrableOn
      (fun t : ℝ => (1 - t) ^ (-(1 : ℝ) / 2) * (ε ^ 2 + t * r ^ 2) ^ (-(3 : ℝ) / 2)) (Ioo 0 1) := by
    have hbeta := integrableOn_Ioo_beta (u := 1) (v := (1 : ℝ) / 2) zero_lt_one (by norm_num)
    refine (hbeta.const_mul (ε ^ (-3 : ℝ))).mono' ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
      intro t ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hden : 0 < ε ^ 2 + t * r ^ 2 := by nlinarith [ht.1, sq_nonneg r, sq_pos_of_pos hε]
      exact ContinuousAt.continuousWithinAt
        (ContinuousAt.mul
          ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h1t.ne'))
          ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).rpow_const (Or.inl hden.ne')))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hden : 0 < ε ^ 2 + t * r ^ 2 := by nlinarith [ht.1, sq_nonneg r, sq_pos_of_pos hε]
      rw [Real.norm_of_nonneg (by positivity)]
      have hle : (ε ^ 2 + t * r ^ 2) ^ (-(3 : ℝ) / 2) ≤ ε ^ (-3 : ℝ) := by
        have h1 : (ε ^ 2 + t * r ^ 2) ^ (-(3 : ℝ) / 2) ≤ (ε ^ 2) ^ (-(3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) (by nlinarith [ht.1, sq_nonneg r]) (by norm_num)
        have h2 : (ε ^ 2) ^ (-(3 : ℝ) / 2) = ε ^ (-3 : ℝ) := by
          rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; congr 1; norm_num
        exact h1.trans_eq h2
      have hsimpl : t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((1 : ℝ) / 2 - 1) = (1 - t) ^ (-(1 : ℝ) / 2) := by
        rw [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, one_mul,
          show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by norm_num]
      rw [hsimpl]
      have hnn : 0 ≤ (1 - t) ^ (-(1 : ℝ) / 2) := by positivity
      nlinarith
  have hF_cont : ContinuousOn F (Icc 0 1) := by
    intro t ht
    have hden : 0 < ε ^ 2 + t * r ^ 2 := by nlinarith [ht.1, sq_nonneg r, sq_pos_of_pos hε]
    have hne : (ε ^ 2 + r ^ 2) * Real.sqrt (ε ^ 2 + t * r ^ 2) ≠ 0 := by positivity
    exact ContinuousAt.continuousWithinAt (ContinuousAt.div (by fun_prop) (by fun_prop) hne)
  have hftc : (∫ t in Ioo (0 : ℝ) 1,
      (1 - t) ^ (-(1 : ℝ) / 2) * (ε ^ 2 + t * r ^ 2) ^ (-(3 : ℝ) / 2)) = F 1 - F 0 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one |>.mpr hint_11)
  rw [hftc]
  simp only [F, sub_self, Real.sqrt_zero, mul_zero, zero_div, sub_zero, Real.sqrt_one, mul_one,
    zero_mul, add_zero, Real.sqrt_sq hε.le]
  have hεne : ε ≠ 0 := hε.ne'
  have hAne : ε ^ 2 + r ^ 2 ≠ 0 := hA.ne'
  field_simp
  ring

lemma K_integrand_one_bound_eps {s ε r t : ℝ} (hs0 : 0 < s) (_hs2 : s < 2)
    (hε : 0 < ε) (_hr : 0 ≤ r) (ht0 : 0 < t) (ht1 : t < 1) :
    |K_integrand 1 s ε r t| ≤
      (1 + s) * ε ^ (-s) * (t ^ ((1 : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2)) := by
  unfold K_integrand
  have h1t : 0 < 1 - t := by linarith
  have hbase : 0 < ε ^ 2 + t * r ^ 2 := by positivity
  have hlin : |((1 : ℕ) / 2 : ℝ) * ε ^ 2 + (((1 : ℕ) - s) / 2) * t * r ^ 2| ≤
      (1 + s) * (ε ^ 2 + t * r ^ 2) := by
    have h1' : |((1 : ℕ) / 2 : ℝ) * ε ^ 2| ≤ (1 + s) * ε ^ 2 := by
      rw [abs_of_nonneg (by positivity)]; push_cast; nlinarith [sq_nonneg ε]
    have h2' : |(((1 : ℕ) - s) / 2) * t * r ^ 2| ≤ (1 + s) * (t * r ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_pos ht0, abs_of_nonneg (sq_nonneg r)]
      have hns : |(((1 : ℕ) : ℝ) - s) / 2| ≤ 1 + s := by
        rw [abs_le]; push_cast; constructor <;> linarith
      have htr : 0 ≤ t * r ^ 2 := by positivity
      calc
        |(((1 : ℕ) : ℝ) - s) / 2| * t * r ^ 2 = |(((1 : ℕ) : ℝ) - s) / 2| * (t * r ^ 2) := by ring
        _ ≤ (1 + s) * (t * r ^ 2) := mul_le_mul_of_nonneg_right hns htr
    calc
      _ ≤ |((1 : ℕ) / 2 : ℝ) * ε ^ 2| + |(((1 : ℕ) - s) / 2) * t * r ^ 2| := abs_add_le _ _
      _ ≤ (1 + s) * ε ^ 2 + (1 + s) * (t * r ^ 2) := add_le_add h1' h2'
      _ = (1 + s) * (ε ^ 2 + t * r ^ 2) := by ring
  have hpow : (ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) * (ε ^ 2 + t * r ^ 2) ≤ ε ^ (-s) := by
    conv_lhs => rhs; rw [← Real.rpow_one (ε ^ 2 + t * r ^ 2)]
    rw [← Real.rpow_add hbase, show -s / 2 - 1 + 1 = -s / 2 by ring]
    calc
      (ε ^ 2 + t * r ^ 2) ^ (-s / 2) ≤ (ε ^ 2) ^ (-s / 2) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) (by nlinarith [ht0, sq_nonneg r]) (by linarith)
      _ = ε ^ (-s) := by
        rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; congr 1; push_cast; ring
  have ht_le : t ^ (((1 : ℕ) + s) / 2 - 1) ≤ t ^ ((1 : ℝ) / 2 - 1) := by
    apply Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le
    push_cast; linarith
  rw [abs_mul, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos h1t _),
    abs_of_pos (Real.rpow_pos_of_pos ht0 _),
    abs_of_pos (Real.rpow_pos_of_pos hbase _)]
  have hnn1 : 0 ≤ (1 - t) ^ (-s / 2) * t ^ (((1 : ℕ) + s) / 2 - 1) *
      (ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) := by positivity
  calc
    _ ≤ (1 - t) ^ (-s / 2) * t ^ (((1 : ℕ) + s) / 2 - 1) *
        (ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) * ((1 + s) * (ε ^ 2 + t * r ^ 2)) :=
      mul_le_mul_of_nonneg_left hlin hnn1
    _ = (1 + s) * (1 - t) ^ (-s / 2) * t ^ (((1 : ℕ) + s) / 2 - 1) *
        ((ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) * (ε ^ 2 + t * r ^ 2)) := by ring
    _ ≤ (1 + s) * (1 - t) ^ (-s / 2) * t ^ (((1 : ℕ) + s) / 2 - 1) * ε ^ (-s) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ (1 + s) * (1 - t) ^ (-s / 2) * t ^ ((1 : ℝ) / 2 - 1) * ε ^ (-s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le (by positivity)) (by positivity)
    _ = (1 + s) * ε ^ (-s) * (t ^ ((1 : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2)) := by ring

lemma integral_K_one_s_zero {s ε : ℝ} (hs1 : 1 < s) (hs2 : s < 2) (hε : 0 < ε) :
    (∫ x : ℝ, ∫ t in Ioo (0 : ℝ) 1, K_integrand 1 s ε |x| t) = 0 := by
  have hs0 : 0 < s := by linarith
  have hbeta : IntegrableOn (fun t : ℝ => t ^ ((1 : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2)) (Ioo 0 1) := by
    simpa [show (1 - s / 2) - 1 = -s / 2 by ring] using
      integrableOn_Ioo_beta (u := (1 : ℝ) / 2) (v := 1 - s / 2) (by norm_num) (by linarith)
  have hcont_t : ∀ x : ℝ, ContinuousOn (fun t : ℝ => K_integrand 1 s ε |x| t) (Ioo 0 1) := by
    intro x t ht
    unfold K_integrand
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have ht0 : 0 < t := ht.1
    have hbase : 0 < ε ^ 2 + t * |x| ^ 2 := by positivity
    have h1 : ContinuousAt (fun z : ℝ => (1 - z) ^ (-s / 2)) t :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h1t.ne')
    have h2 : ContinuousAt (fun z : ℝ => z ^ (((1 : ℕ) + s) / 2 - 1)) t :=
      continuousAt_id.rpow_const (Or.inl ht0.ne')
    have h3 : ContinuousAt (fun z : ℝ => (ε ^ 2 + z * |x| ^ 2) ^ (-s / 2 - 1)) t :=
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).rpow_const (Or.inl hbase.ne')
    have h4 : ContinuousAt (fun z : ℝ => ((1 : ℕ) : ℝ) / 2 * ε ^ 2 +
        (((1 : ℕ) : ℝ) - s) / 2 * z * |x| ^ 2) t :=
      continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)
    exact (((h1.mul h2).mul h3).mul h4).continuousWithinAt
  have hint_t : ∀ x : ℝ, IntegrableOn (fun t : ℝ => K_integrand 1 s ε |x| t) (Ioo 0 1) := by
    intro x
    refine (hbeta.const_mul ((1 + s) * ε ^ (-s))).mono'
      ((hcont_t x).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    exact K_integrand_one_bound_eps hs0 hs2 hε (abs_nonneg x) ht.1 ht.2
  have hprod : Integrable (Function.uncurry fun (x t : ℝ) => K_integrand 1 s ε |x| t)
      (volume.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [integrable_prod_iff]
    · constructor
      · filter_upwards with x
        exact hint_t x
      · have hjb : Integrable (fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-s / 2)) volume := by
          have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := s) (by simp; linarith)
          simpa [neg_div] using h
        set B₀ : ℝ := ∫ t in Ioo (0 : ℝ) 1, t ^ ((1 : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2)
        have hB0 : 0 ≤ B₀ := setIntegral_nonneg measurableSet_Ioo fun t ht =>
          mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
        refine (hjb.const_mul (max ((1 + s) * ε ^ (-s) * B₀ * 2 ^ (s / 2))
          ((1 + s) * 2 ^ (s / 2) * B₀))).mono' ?_ ?_
        · exact AEStronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo (0 : ℝ) 1)) (by
            have hmeas : Measurable (Function.uncurry fun (x t : ℝ) => ‖K_integrand 1 s ε |x| t‖) := by
              unfold Function.uncurry K_integrand
              fun_prop
            exact hmeas.aestronglyMeasurable)
        · filter_upwards with x
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          by_cases hx1 : |x| ≤ 1
          · have h1 : (∫ t in Ioo (0 : ℝ) 1, ‖K_integrand 1 s ε |x| t‖) ≤
                (1 + s) * ε ^ (-s) * B₀ := by
              rw [← integral_const_mul]
              exact setIntegral_mono_on (hint_t x).norm (hbeta.const_mul _) measurableSet_Ioo
                fun t ht => by
                  rw [Real.norm_eq_abs]
                  exact K_integrand_one_bound_eps hs0 hs2 hε (abs_nonneg x) ht.1 ht.2
            have h2 : (1 : ℝ) ≤ 2 ^ (s / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2) := by
              have hle2 : 1 + ‖x‖ ^ 2 ≤ 2 := by
                rw [Real.norm_eq_abs]; nlinarith [abs_nonneg x]
              have hpow2 : (2 : ℝ) ^ (-s / 2) ≤ (1 + ‖x‖ ^ 2) ^ (-s / 2) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hle2 (by linarith)
              have hinv : (2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (-s / 2) = 1 := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                  show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
              calc
                1 = (2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (-s / 2) := hinv.symm
                _ ≤ (2 : ℝ) ^ (s / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2) :=
                  mul_le_mul_of_nonneg_left hpow2 (by positivity)
            have hle_max : (1 + s) * ε ^ (-s) * B₀ * 2 ^ (s / 2) ≤
                max ((1 + s) * ε ^ (-s) * B₀ * 2 ^ (s / 2)) ((1 + s) * 2 ^ (s / 2) * B₀) :=
              le_max_left _ _
            calc
              (∫ t in Ioo (0 : ℝ) 1, ‖K_integrand 1 s ε |x| t‖)
                ≤ (1 + s) * ε ^ (-s) * B₀ * 1 := by linarith
              _ ≤ (1 + s) * ε ^ (-s) * B₀ * (2 ^ (s / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2)) :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = ((1 + s) * ε ^ (-s) * B₀ * 2 ^ (s / 2)) * (1 + ‖x‖ ^ 2) ^ (-s / 2) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hle_max (by positivity)
          · push Not at hx1
            have hx0 : 0 < |x| := by linarith
            have h1 : (∫ t in Ioo (0 : ℝ) 1, ‖K_integrand 1 s ε |x| t‖) ≤
                (1 + s) * |x| ^ (-s) * B₀ := by
              rw [← integral_const_mul]
              exact setIntegral_mono_on (hint_t x).norm (hbeta.const_mul _) measurableSet_Ioo
                fun t ht => by
                  rw [Real.norm_eq_abs]
                  simpa using K_integrand_bound 1 hs0 hs2 hε hx0 ht.1 ht.2
            have h2 : |x| ^ (-s) ≤ 2 ^ (s / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2) := by
              have hle2 : 1 + ‖x‖ ^ 2 ≤ 2 * |x| ^ 2 := by
                rw [Real.norm_eq_abs]; nlinarith
              have hpow2 : (2 * |x| ^ 2) ^ (-s / 2) ≤ (1 + ‖x‖ ^ 2) ^ (-s / 2) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hle2 (by linarith)
              rw [Real.mul_rpow (by norm_num) (sq_nonneg _),
                ← Real.rpow_natCast |x| 2, ← Real.rpow_mul hx0.le,
                show ((2 : ℕ) : ℝ) * (-s / 2) = -s by push_cast; ring] at hpow2
              have hinv : (2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (-s / 2) = 1 := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                  show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
              calc
                |x| ^ (-s) = (2 : ℝ) ^ (s / 2) * ((2 : ℝ) ^ (-s / 2) * |x| ^ (-s)) := by
                  rw [← mul_assoc, hinv, one_mul]
                _ ≤ (2 : ℝ) ^ (s / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2) :=
                  mul_le_mul_of_nonneg_left hpow2 (by positivity)
            have hle_max : (1 + s) * 2 ^ (s / 2) * B₀ ≤
                max ((1 + s) * ε ^ (-s) * B₀ * 2 ^ (s / 2)) ((1 + s) * 2 ^ (s / 2) * B₀) :=
              le_max_right _ _
            calc
              (∫ t in Ioo (0 : ℝ) 1, ‖K_integrand 1 s ε |x| t‖)
                ≤ (1 + s) * |x| ^ (-s) * B₀ := h1
              _ ≤ (1 + s) * (2 ^ (s / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2)) * B₀ := by
                  have hnn : 0 ≤ (1 + s) * B₀ := by positivity
                  nlinarith
              _ = ((1 + s) * 2 ^ (s / 2) * B₀) * (1 + ‖x‖ ^ 2) ^ (-s / 2) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hle_max (by positivity)
    · have hmeas : Measurable (Function.uncurry fun (x t : ℝ) => K_integrand 1 s ε |x| t) := by
        unfold Function.uncurry K_integrand
        fun_prop
      exact hmeas.aestronglyMeasurable
  rw [MeasureTheory.integral_integral_swap hprod]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have ht0 : 0 < t := ht.1
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have hfactor : (fun x : ℝ => K_integrand 1 s ε |x| t) =
      (fun x : ℝ => (1 - t) ^ (-s / 2) * t ^ (((1 : ℕ) + s) / 2 - 1) *
        ((ε ^ 2 + t * x ^ 2) ^ (-s / 2 - 1) * ((1 / 2 : ℝ) * ε ^ 2 + ((1 - s) / 2) * t * x ^ 2))) := by
    funext x
    unfold K_integrand
    simp only [sq_abs]
    push_cast
    ring
  rw [hfactor, integral_const_mul]
  suffices hzero : (∫ x : ℝ, (ε ^ 2 + t * x ^ 2) ^ (-s / 2 - 1) *
      ((1 / 2 : ℝ) * ε ^ 2 + ((1 - s) / 2) * t * x ^ 2)) = 0 by
    rw [hzero, mul_zero]
  let G : ℝ → ℝ := fun x => (1 / 2 : ℝ) * x * (ε ^ 2 + t * x ^ 2) ^ (-s / 2)
  have hG_deriv : ∀ x : ℝ, HasDerivAt G
      ((ε ^ 2 + t * x ^ 2) ^ (-s / 2 - 1) * ((1 / 2 : ℝ) * ε ^ 2 + ((1 - s) / 2) * t * x ^ 2)) x := by
    intro x
    have hbase : 0 < ε ^ 2 + t * x ^ 2 := by positivity
    have h1 : HasDerivAt (fun z : ℝ => (1 / 2 : ℝ) * z) (1 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun z : ℝ => ε ^ 2 + t * z ^ 2) (2 * t * x) x := by
      have := (hasDerivAt_pow 2 x).const_mul t |>.const_add (ε ^ 2)
      refine this.congr_deriv ?_; ring
    have h3 := h2.rpow_const (Or.inl hbase.ne') (p := -s / 2)
    have h4 := h1.mul h3
    refine h4.congr_deriv ?_
    have hsplit : (ε ^ 2 + t * x ^ 2) ^ (-s / 2) =
        (ε ^ 2 + t * x ^ 2) ^ (-s / 2 - 1) * (ε ^ 2 + t * x ^ 2) := by
      conv_rhs => rhs; rw [← Real.rpow_one (ε ^ 2 + t * x ^ 2)]
      rw [← Real.rpow_add hbase]; congr 1; ring
    rw [hsplit]
    ring
  have hG'_int : Integrable (fun x : ℝ => (ε ^ 2 + t * x ^ 2) ^ (-s / 2 - 1) *
      ((1 / 2 : ℝ) * ε ^ 2 + ((1 - s) / 2) * t * x ^ 2)) volume := by
    have hjb : Integrable (fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-s / 2)) volume := by
      simpa [neg_div] using integrable_rpow_neg_one_add_norm_sq (E := ℝ) (r := s) (by simp; linarith)
    set c₀ : ℝ := min (ε ^ 2) t
    have hc₀ : 0 < c₀ := lt_min (sq_pos_of_pos hε) ht0
    refine (hjb.const_mul ((1 + s) * c₀ ^ (-s / 2))).mono' (by fun_prop) ?_
    filter_upwards with x
    have hbase : 0 < ε ^ 2 + t * x ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hbase _)]
    have hlin : |(1 / 2 : ℝ) * ε ^ 2 + ((1 - s) / 2) * t * x ^ 2| ≤ (1 + s) * (ε ^ 2 + t * x ^ 2) := by
      have h1' : |(1 / 2 : ℝ) * ε ^ 2| ≤ (1 + s) * ε ^ 2 := by
        rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg ε]
      have h2' : |((1 - s) / 2) * t * x ^ 2| ≤ (1 + s) * (t * x ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos ht0, abs_of_nonneg (sq_nonneg x)]
        have hns : |(1 - s) / 2| ≤ 1 + s := by rw [abs_le]; constructor <;> linarith
        have htx : 0 ≤ t * x ^ 2 := by positivity
        calc
          |(1 - s) / 2| * t * x ^ 2 = |(1 - s) / 2| * (t * x ^ 2) := by ring
          _ ≤ (1 + s) * (t * x ^ 2) := mul_le_mul_of_nonneg_right hns htx
      calc
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add h1' h2'
        _ = _ := by ring
    have hbase_ge : c₀ * (1 + ‖x‖ ^ 2) ≤ ε ^ 2 + t * x ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      have hle1 : c₀ ≤ ε ^ 2 := min_le_left _ _
      have hle2 : c₀ ≤ t := min_le_right _ _
      nlinarith [sq_nonneg x]
    have hpow : (ε ^ 2 + t * x ^ 2) ^ (-s / 2 - 1) * (ε ^ 2 + t * x ^ 2) ≤
        c₀ ^ (-s / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2) := by
      conv_lhs => rhs; rw [← Real.rpow_one (ε ^ 2 + t * x ^ 2)]
      rw [← Real.rpow_add hbase, show -s / 2 - 1 + 1 = -s / 2 by ring]
      calc
        (ε ^ 2 + t * x ^ 2) ^ (-s / 2) ≤ (c₀ * (1 + ‖x‖ ^ 2)) ^ (-s / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hbase_ge (by linarith)
        _ = c₀ ^ (-s / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2) :=
          Real.mul_rpow hc₀.le (by positivity)
    calc
      (ε ^ 2 + t * x ^ 2) ^ (-s / 2 - 1) * |(1 / 2 : ℝ) * ε ^ 2 + ((1 - s) / 2) * t * x ^ 2|
        ≤ (ε ^ 2 + t * x ^ 2) ^ (-s / 2 - 1) * ((1 + s) * (ε ^ 2 + t * x ^ 2)) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = (1 + s) * ((ε ^ 2 + t * x ^ 2) ^ (-s / 2 - 1) * (ε ^ 2 + t * x ^ 2)) := by ring
      _ ≤ (1 + s) * (c₀ ^ (-s / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (1 + s) * c₀ ^ (-s / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2) := by ring
  have hG_top : Tendsto G atTop (𝓝 0) := by
    have hbound : ∀ᶠ x : ℝ in atTop, ‖G x‖ ≤ ((1 / 2 : ℝ) * t ^ (-s / 2)) * x ^ (1 - s) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.norm_eq_abs]
      dsimp only [G]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hx,
        abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      have hle : (ε ^ 2 + t * x ^ 2) ^ (-s / 2) ≤ t ^ (-s / 2) * x ^ (-s) := by
        calc
          (ε ^ 2 + t * x ^ 2) ^ (-s / 2) ≤ (t * x ^ 2) ^ (-s / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg ε]) (by linarith)
          _ = t ^ (-s / 2) * x ^ (-s) := by
            rw [Real.mul_rpow ht0.le (sq_nonneg x), ← Real.rpow_natCast x 2,
              ← Real.rpow_mul hx.le, show ((2 : ℕ) : ℝ) * (-s / 2) = -s by push_cast; ring]
      have hpowx : x * x ^ (-s) = x ^ (1 - s) := by
        conv_lhs => lhs; rw [← Real.rpow_one x]
        rw [← Real.rpow_add hx, sub_eq_add_neg]
      calc
        1 / 2 * x * (ε ^ 2 + t * x ^ 2) ^ (-s / 2)
          ≤ 1 / 2 * x * (t ^ (-s / 2) * x ^ (-s)) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 / 2 * t ^ (-s / 2) * (x * x ^ (-s)) := by ring
        _ = 1 / 2 * t ^ (-s / 2) * x ^ (1 - s) := by rw [hpowx]
    have htend : Tendsto (fun x : ℝ => ((1 / 2 : ℝ) * t ^ (-s / 2)) * x ^ (1 - s)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ => ((1 / 2 : ℝ) * t ^ (-s / 2)) * x ^ (-(s - 1))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (show 0 < s - 1 by linarith)).const_mul
          ((1 / 2 : ℝ) * t ^ (-s / 2))
      simpa [show -(s - 1) = 1 - s by ring] using h0
    exact squeeze_zero_norm' hbound htend
  have hG_bot : Tendsto G atBot (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => -G (-x)) atBot (𝓝 (-0)) :=
      (hG_top.comp tendsto_neg_atBot_atTop).neg
    simpa [G] using h2
  have hval := MeasureTheory.integral_of_hasDerivAt_of_tendsto hG_deriv hG'_int hG_bot hG_top
  linarith

-- Section 4: Space n integrability helpers and exact identity fractionalLaplacian (L_eps eps) = K_kernel

lemma nontrivial_space {n : ℕ} (hn : 1 ≤ n) : Nontrivial (Space n) := by
  refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, by omega⟩
  simp at h0

lemma finrank_space (n : ℕ) : Module.finrank ℝ (Space n) = n := by
  simp [Space, OMA.S_mo_397681.Space]

lemma integrableOn_ball_norm_rpow {n : ℕ} (hn : 1 ≤ n) {α R : ℝ} (hα : α < (n : ℝ)) (hR : 0 < R) :
    IntegrableOn (fun y : Space n => ‖y‖ ^ (-α)) (Metric.ball 0 R) := by
  have : Nontrivial (Space n) := nontrivial_space hn
  have hmeas : AEStronglyMeasurable (fun y : Space n => ‖y‖ ^ (-α))
      (volume.restrict (Metric.ball 0 R)) :=
    (by fun_prop : Measurable fun y : Space n => ‖y‖ ^ (-α)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  by_cases hα0 : α ≤ 0
  · have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space n) R)) :=
      ⟨by simp [measure_ball_lt_top]⟩
    refine HasFiniteIntegral.of_bounded (C := R ^ (-α)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
    exact Real.rpow_le_rpow (norm_nonneg y) hy.le (by linarith)
  · push Not at hα0
    -- Partition ball 0 R into {0} and dyadic annuli
    let A : ℕ → Set (Space n) := fun k =>
      Metric.ball 0 (R / (2 : ℝ) ^ k) \ Metric.ball 0 (R / (2 : ℝ) ^ (k + 1))
    have hcov : Metric.ball (0 : Space n) R ⊆ {(0 : Space n)} ∪ ⋃ k : ℕ, A k := by
      intro y hyR
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      · right
        rw [Metric.mem_ball, dist_zero_right] at hyR
        have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hlt : ∃ k : ℕ, R / (2 : ℝ) ^ (k + 1) ≤ ‖y‖ := by
          have htend : Tendsto (fun k : ℕ => R / (2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
            have h2 : Tendsto (fun k : ℕ => ((2 : ℝ) ^ (k + 1))⁻¹) atTop (𝓝 0) := by
              have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
              have hshift := this.comp (tendsto_add_atTop_nat 1)
              simpa [one_div, inv_pow, Function.comp_def] using hshift
            simpa [div_eq_mul_inv] using h2.const_mul R
          exact ((htend.eventually (gt_mem_nhds hyn)).exists).imp fun k hk => hk.le
        classical
        have hk : R / (2 : ℝ) ^ (Nat.find hlt + 1) ≤ ‖y‖ := Nat.find_spec hlt
        have hklt : ‖y‖ < R / (2 : ℝ) ^ (Nat.find hlt) := by
          cases hfind : Nat.find hlt with
          | zero => simpa using hyR
          | succ m =>
            have hnot := Nat.find_min hlt (show m < Nat.find hlt by omega)
            push Not at hnot
            exact hnot
        exact mem_iUnion.mpr ⟨Nat.find hlt, by
          simp only [A, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt]
          exact ⟨hklt, hk⟩⟩
    have hfin : (∫⁻ y in Metric.ball (0 : Space n) R, ‖‖y‖ ^ (-α)‖ₑ) < ⊤ := by
      have hzero : (∫⁻ y in ({(0 : Space n)} : Set (Space n)), ‖‖y‖ ^ (-α)‖ₑ) = 0 :=
        setLIntegral_measure_zero _ _ (measure_singleton 0)
      calc
        (∫⁻ y in Metric.ball (0 : Space n) R, ‖‖y‖ ^ (-α)‖ₑ)
          ≤ ∫⁻ y in ({(0 : Space n)} : Set (Space n)) ∪ ⋃ k : ℕ, A k, ‖‖y‖ ^ (-α)‖ₑ :=
            MeasureTheory.lintegral_mono_set hcov
        _ ≤ (∫⁻ y in ({(0 : Space n)} : Set (Space n)), ‖‖y‖ ^ (-α)‖ₑ) +
              ∫⁻ y in ⋃ k : ℕ, A k, ‖‖y‖ ^ (-α)‖ₑ :=
            MeasureTheory.lintegral_union_le _ _ _
        _ = ∫⁻ y in ⋃ k : ℕ, A k, ‖‖y‖ ^ (-α)‖ₑ := by rw [hzero, zero_add]
        _ ≤ ∑' k : ℕ, ∫⁻ y in A k, ‖‖y‖ ^ (-α)‖ₑ :=
            MeasureTheory.lintegral_iUnion_le _ _
        _ ≤ ∑' k : ℕ, ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-α)) *
              (ENNReal.ofReal ((R / (2 : ℝ) ^ k) ^ n) * volume (Metric.ball (0 : Space n) 1)) := by
            refine ENNReal.tsum_le_tsum fun k => ?_
            have hbound : ∀ y ∈ A k, ‖‖y‖ ^ (-α)‖ₑ ≤ ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-α)) := by
              intro y hy
              simp only [A, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt] at hy
              rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg y) _)]
              exact ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow_of_nonpos (by positivity) hy.2 (by linarith))
            calc
              (∫⁻ y in A k, ‖‖y‖ ^ (-α)‖ₑ)
                ≤ ∫⁻ _y in A k, ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-α)) :=
                  setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hbound
              _ = ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-α)) * volume (A k) := by
                  rw [setLIntegral_const]
              _ ≤ ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-α)) *
                    volume (Metric.ball (0 : Space n) (R / (2 : ℝ) ^ k)) :=
                  mul_le_mul_of_nonneg_left (measure_mono sdiff_subset) zero_le
              _ = ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-α)) *
                    (ENNReal.ofReal ((R / (2 : ℝ) ^ k) ^ n) * volume (Metric.ball (0 : Space n) 1)) := by
                  rw [Measure.addHaar_ball volume (0 : Space n) (by positivity), finrank_space]
        _ < ⊤ := by
            set C : ℝ := R ^ ((n : ℝ) - α) * (2 : ℝ) ^ α
            set q : ℝ := (2 : ℝ) ^ (α - (n : ℝ))
            have hq0 : 0 ≤ q := by positivity
            have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
            have hterm : ∀ k : ℕ,
                ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-α)) *
                  (ENNReal.ofReal ((R / (2 : ℝ) ^ k) ^ n) * volume (Metric.ball (0 : Space n) 1)) =
                (ENNReal.ofReal C * volume (Metric.ball (0 : Space n) 1)) * ENNReal.ofReal (q ^ k) := by
              intro k
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_right_comm,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              have h1 : (R / (2 : ℝ) ^ (k + 1)) ^ (-α) = R ^ (-α) * (2 : ℝ) ^ (α * ((k : ℝ) + 1)) := by
                rw [Real.div_rpow hR.le (by positivity),
                  ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num),
                  div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
                congr 2; push_cast; ring
              have h2 : (R / (2 : ℝ) ^ k) ^ n = R ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (k : ℝ)) := by
                rw [← Real.rpow_natCast (R / (2 : ℝ) ^ k) n, Real.div_rpow hR.le (by positivity),
                  ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
                  div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
                congr 2; ring
              have h3 : q ^ k = (2 : ℝ) ^ ((α - (n : ℝ)) * (k : ℝ)) := by
                dsimp only [q]
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              rw [h1, h2, h3]
              dsimp only [C]
              calc
                R ^ (-α) * (2 : ℝ) ^ (α * ((k : ℝ) + 1)) * (R ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (k : ℝ)))
                  = (R ^ (n : ℝ) * R ^ (-α)) * ((2 : ℝ) ^ (α * ((k : ℝ) + 1)) * (2 : ℝ) ^ (-(n : ℝ) * (k : ℝ))) := by ring
                _ = R ^ ((n : ℝ) - α) * (2 : ℝ) ^ (α + (α - (n : ℝ)) * (k : ℝ)) := by
                    rw [← Real.rpow_add hR, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                    congr 2; ring
                _ = R ^ ((n : ℝ) - α) * (2 : ℝ) ^ α * (2 : ℝ) ^ ((α - (n : ℝ)) * (k : ℝ)) := by
                    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring
            simp_rw [hterm]
            rw [ENNReal.tsum_mul_left]
            have hball_lt : volume (Metric.ball (0 : Space n) 1) < ⊤ := measure_ball_lt_top
            have hsum_lt : (∑' k : ℕ, ENNReal.ofReal (q ^ k)) < ⊤ := by
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg hq0 k) (summable_geometric_of_lt_one hq0 hq1)]
              exact ENNReal.ofReal_lt_top
            exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hball_lt) hsum_lt
    exact hfin

lemma integrableOn_compl_ball_norm_rpow {n : ℕ} {α R : ℝ} (hα : (n : ℝ) < α) (hR : 0 < R) :
    IntegrableOn (fun y : Space n => ‖y‖ ^ (-α)) (Metric.ball 0 R)ᶜ := by
  have hjb : Integrable (fun y : Space n => (1 + ‖y‖ ^ 2) ^ (-α / 2)) volume := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := Space n) (μ := volume) (r := α)
      (by rw [finrank_space]; exact hα)
    simpa [neg_div] using h
  have hα0 : 0 < α := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  refine (hjb.integrableOn.const_mul ((1 + R⁻¹ ^ 2) ^ (α / 2))).mono'
    (by fun_prop : Measurable fun y : Space n => ‖y‖ ^ (-α)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
  simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
  have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hR hy
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)]
  have hle : 1 + ‖y‖ ^ 2 ≤ (1 + R⁻¹ ^ 2) * ‖y‖ ^ 2 := by
    have h1 : 1 ≤ R⁻¹ ^ 2 * ‖y‖ ^ 2 := by
      have : 1 ≤ R⁻¹ * ‖y‖ := by
        rw [inv_mul_eq_div, one_le_div hR]; exact hy
      nlinarith
    nlinarith
  have hpow : ((1 + R⁻¹ ^ 2) * ‖y‖ ^ 2) ^ (-α / 2) ≤ (1 + ‖y‖ ^ 2) ^ (-α / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
  have hpow' : (1 + R⁻¹ ^ 2) ^ (-α / 2) * ‖y‖ ^ (-α) ≤ (1 + ‖y‖ ^ 2) ^ (-α / 2) := by
    have hsplit : ((1 + R⁻¹ ^ 2) * ‖y‖ ^ 2) ^ (-α / 2) =
        (1 + R⁻¹ ^ 2) ^ (-α / 2) * ‖y‖ ^ (-α) := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast ‖y‖ 2,
        ← Real.rpow_mul hy0.le, show ((2 : ℕ) : ℝ) * (-α / 2) = -α by push_cast; ring]
    exact hsplit ▸ hpow
  have hinv : (1 + R⁻¹ ^ 2) ^ (α / 2) * (1 + R⁻¹ ^ 2) ^ (-α / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), show α / 2 + -α / 2 = 0 by ring, Real.rpow_zero]
  calc
    ‖y‖ ^ (-α) = (1 + R⁻¹ ^ 2) ^ (α / 2) * ((1 + R⁻¹ ^ 2) ^ (-α / 2) * ‖y‖ ^ (-α)) := by
      rw [← mul_assoc, hinv, one_mul]
    _ ≤ (1 + R⁻¹ ^ 2) ^ (α / 2) * (1 + ‖y‖ ^ 2) ^ (-α / 2) :=
      mul_le_mul_of_nonneg_left hpow' (by positivity)

lemma abs_log_le_rpow_add {r : ℝ} (hr : 0 < r) :
    |Real.log r| ≤ 2 * r ^ (-(1 / 2 : ℝ)) + r := by
  by_cases h1 : 1 ≤ r
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have hle : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr
    have hnn : 0 ≤ 2 * r ^ (-(1 / 2 : ℝ)) := by positivity
    linarith
  · push Not at h1
    rw [abs_of_nonpos (Real.log_nonpos hr.le h1.le)]
    have hpow : 0 < r ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hr _
    have hlog : Real.log (r ^ (-(1 / 2 : ℝ))) ≤ r ^ (-(1 / 2 : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos hpow
    rw [Real.log_rpow hr] at hlog
    linarith

lemma integrableOn_ball_abs_log {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y : Space n => |Real.log ‖y‖|) (Metric.ball 0 R) := by
  have : Nontrivial (Space n) := nontrivial_space hn
  have h1 : IntegrableOn (fun y : Space n => ‖y‖ ^ (-(1 / 2 : ℝ))) (Metric.ball 0 R) :=
    integrableOn_ball_norm_rpow hn (by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith) hR
  have h2 : IntegrableOn (fun y : Space n => ‖y‖) (Metric.ball 0 R) :=
    (continuous_norm.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space n) R)).mono_set
      Metric.ball_subset_closedBall
  refine ((h1.const_mul 2).add h2).mono'
    (by fun_prop : Measurable fun y : Space n => |Real.log ‖y‖|).aestronglyMeasurable ?_
  have hne : ∀ᵐ y : Space n ∂volume.restrict (Metric.ball 0 R), y ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Space n))] with y hy _
    exact hy
  filter_upwards [hne] with y hy
  rw [Real.norm_eq_abs, abs_abs]
  exact abs_log_le_rpow_add (norm_pos_iff.mpr hy)

lemma log_le_rpow_div {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    Real.log r ≤ r ^ δ / δ := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr δ)
  rw [Real.log_rpow hr] at h
  rw [le_div_iff₀ hδ]
  linarith

lemma integrableOn_compl_ball_log_mul_norm_rpow {n : ℕ} {α R : ℝ} (hα : (n : ℝ) < α) (hR : 0 < R) :
    IntegrableOn (fun y : Space n => Real.log (1 + ‖y‖) * ‖y‖ ^ (-α)) (Metric.ball 0 R)ᶜ := by
  set δ : ℝ := (α - (n : ℝ)) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hβ : (n : ℝ) < α - δ := by dsimp only [δ]; linarith
  have hint := integrableOn_compl_ball_norm_rpow (n := n) hβ hR
  set C : ℝ := ((1 / R + 1) ^ δ) / δ
  refine (hint.const_mul C).mono'
    (by fun_prop : Measurable fun y : Space n => Real.log (1 + ‖y‖) * ‖y‖ ^ (-α)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
  simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
  have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hR hy
  rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg hy0.le _))]
  have h1 : 1 + ‖y‖ ≤ (1 / R + 1) * ‖y‖ := by
    have : 1 ≤ (1 / R) * ‖y‖ := by rw [one_div, inv_mul_eq_div, one_le_div hR]; exact hy
    linarith
  have hlog : Real.log (1 + ‖y‖) ≤ C * ‖y‖ ^ δ := by
    calc
      Real.log (1 + ‖y‖) ≤ (1 + ‖y‖) ^ δ / δ := log_le_rpow_div (by linarith) hδ
      _ ≤ ((1 / R + 1) * ‖y‖) ^ δ / δ :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith) h1 hδ.le) hδ.le
      _ = C * ‖y‖ ^ δ := by
          rw [Real.mul_rpow (by positivity) hy0.le]; dsimp only [C]; ring
  have hpow : ‖y‖ ^ δ * ‖y‖ ^ (-α) = ‖y‖ ^ (-(α - δ)) := by
    rw [← Real.rpow_add hy0]; congr 1; ring
  calc
    Real.log (1 + ‖y‖) * ‖y‖ ^ (-α)
      ≤ (C * ‖y‖ ^ δ) * ‖y‖ ^ (-α) := mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = C * (‖y‖ ^ δ * ‖y‖ ^ (-α)) := by ring
    _ = C * ‖y‖ ^ (-(α - δ)) := by rw [hpow]

-- Elementary log(1 + u) bound and uniform second-difference bound for L_eps

lemma abs_log_one_add_le {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have h1u : (1 / 2 : ℝ) ≤ 1 + u := by linarith
  have hpos : 0 < 1 + u := by linarith
  rw [abs_le]
  constructor
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have h2 : (1 + u)⁻¹ - 1 = -u / (1 + u) := by
      have hne : 1 + u ≠ 0 := hpos.ne'
      field_simp
      ring
    rw [h2] at h
    have h3 : -u / (1 + u) ≤ 2 * |u| := by
      rw [div_le_iff₀ hpos]
      have habs : -u ≤ |u| := neg_le_abs u
      nlinarith [abs_nonneg u]
    linarith
  · have h := Real.log_le_sub_one_of_pos hpos
    have habs : u ≤ |u| := le_abs_self u
    linarith [abs_nonneg u]

lemma L_eps_second_diff_bound {n : ℕ} {ε : ℝ} (x y : Space n)
    (hpos : 0 < ‖x‖ ^ 2 + ε ^ 2) (hy : ‖y‖ ^ 2 ≤ (‖x‖ ^ 2 + ε ^ 2) / 8) :
    |L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2| ≤
      7 * ‖y‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) := by
  set A : ℝ := ‖x‖ ^ 2 + ε ^ 2
  set B : ℝ := ‖y‖ ^ 2
  set C : ℝ := ⟪x, y⟫_ℝ
  have hplus : ‖x + y‖ ^ 2 + ε ^ 2 = A + B + 2 * C := by
    rw [norm_add_sq_real]
    dsimp only [A, B, C]
    ring
  have hminus : ‖x - y‖ ^ 2 + ε ^ 2 = A + B - 2 * C := by
    rw [norm_sub_sq_real]
    dsimp only [A, B, C]
    ring
  have hCS : C ^ 2 ≤ ‖x‖ ^ 2 * B := by
    have h := abs_real_inner_le_norm x y
    have hsq : |C| ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hsq
    dsimp only [B]
    nlinarith
  have hCA : C ^ 2 ≤ A * B := by
    have hle : ‖x‖ ^ 2 ≤ A := by dsimp only [A]; linarith [sq_nonneg ε]
    have hB0 : 0 ≤ B := sq_nonneg _
    nlinarith
  have hprod_eq : (‖x + y‖ ^ 2 + ε ^ 2) * (‖x - y‖ ^ 2 + ε ^ 2) =
      A ^ 2 + (2 * A * B + B ^ 2 - 4 * C ^ 2) := by
    rw [hplus, hminus]; ring
  set u : ℝ := (2 * A * B + B ^ 2 - 4 * C ^ 2) / A ^ 2
  have hu_ge : -(1 / 2 : ℝ) ≤ u := by
    dsimp only [u]
    rw [le_div_iff₀ (sq_pos_of_pos hpos)]
    have hB0 : 0 ≤ B := sq_nonneg _
    nlinarith
  have hu_abs : |u| ≤ 7 * B / A := by
    dsimp only [u]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hpos), div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
    have hB0 : 0 ≤ B := sq_nonneg _
    have h1 : |2 * A * B + B ^ 2 - 4 * C ^ 2| ≤ 6 * A * B + B ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg C]
    have h2 : B ^ 2 ≤ A * B := by nlinarith
    nlinarith
  have hprod_pos : 0 < (‖x + y‖ ^ 2 + ε ^ 2) * (‖x - y‖ ^ 2 + ε ^ 2) := by
    rw [hprod_eq]
    have : 0 < A ^ 2 * (1 + u) := mul_pos (sq_pos_of_pos hpos) (by linarith)
    have heq : A ^ 2 * (1 + u) = A ^ 2 + (2 * A * B + B ^ 2 - 4 * C ^ 2) := by
      dsimp only [u]
      have hne : A ^ 2 ≠ 0 := (sq_pos_of_pos hpos).ne'
      field_simp
    linarith
  have hp1 : 0 < ‖x + y‖ ^ 2 + ε ^ 2 := by
    by_contra h
    push Not at h
    have h0 : ‖x + y‖ ^ 2 + ε ^ 2 = 0 := le_antisymm h (by positivity)
    rw [h0, zero_mul] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  have hp2 : 0 < ‖x - y‖ ^ 2 + ε ^ 2 := by
    by_contra h
    push Not at h
    have h0 : ‖x - y‖ ^ 2 + ε ^ 2 = 0 := le_antisymm h (by positivity)
    rw [h0, mul_zero] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  have hdiff : L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2 =
      -(1 / 4 : ℝ) * Real.log (1 + u) := by
    unfold L_eps
    have h1u : 1 + u = ((‖x + y‖ ^ 2 + ε ^ 2) * (‖x - y‖ ^ 2 + ε ^ 2)) / A ^ 2 := by
      rw [hprod_eq]
      dsimp only [u]
      have hne : A ^ 2 ≠ 0 := (sq_pos_of_pos hpos).ne'
      field_simp
    rw [h1u, Real.log_div hprod_pos.ne' (sq_pos_of_pos hpos).ne',
      Real.log_mul hp1.ne' hp2.ne', Real.log_pow]
    push_cast
    dsimp only [A]
    ring
  rw [hdiff, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hlog := abs_log_one_add_le hu_ge
  dsimp only [A, B] at hu_abs ⊢
  have hnn : 0 ≤ 7 * ‖y‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) := by positivity
  linarith

lemma L_eps_abs_bound {n : ℕ} {ε : ℝ} (hε : 0 < ε) (z : Space n) :
    |L_eps ε z| ≤ |Real.log ε| + Real.log (1 + ε) + Real.log (1 + ‖z‖) := by
  unfold L_eps
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : ε ^ 2 ≤ ‖z‖ ^ 2 + ε ^ 2 := by linarith [sq_nonneg ‖z‖]
  have h2 : ‖z‖ ^ 2 + ε ^ 2 ≤ ((1 + ε) * (1 + ‖z‖)) ^ 2 := by
    have hz : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith
  have hlo : 2 * Real.log ε ≤ Real.log (‖z‖ ^ 2 + ε ^ 2) := by
    calc
      2 * Real.log ε = Real.log (ε ^ 2) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ Real.log (‖z‖ ^ 2 + ε ^ 2) := Real.log_le_log (sq_pos_of_pos hε) h1
  have hhi : Real.log (‖z‖ ^ 2 + ε ^ 2) ≤ 2 * (Real.log (1 + ε) + Real.log (1 + ‖z‖)) := by
    calc
      Real.log (‖z‖ ^ 2 + ε ^ 2) ≤ Real.log (((1 + ε) * (1 + ‖z‖)) ^ 2) :=
        Real.log_le_log (by positivity) h2
      _ = 2 * (Real.log (1 + ε) + Real.log (1 + ‖z‖)) := by
        rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)]; push_cast; ring
  have hlog1 : 0 ≤ Real.log (1 + ε) := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log (1 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
  have habs : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
  have habs0 : 0 ≤ |Real.log ε| := abs_nonneg _
  have habs_log : |Real.log (‖z‖ ^ 2 + ε ^ 2)| ≤ 2 * (|Real.log ε| + Real.log (1 + ε) + Real.log (1 + ‖z‖)) := by
    rw [abs_le]
    constructor <;> linarith
  linarith

lemma integrable_L_eps_second_diff {n : ℕ} {s ε : ℝ} (hn : 1 ≤ n) (hs0 : 0 < s) (hs2 : s < 2)
    (hε : 0 < ε) (x : Space n) :
    Integrable (fun y : Space n =>
      (L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)) volume := by
  set R : ℝ := ε / 3
  have hR : 0 < R := by positivity
  have hmeas : AEStronglyMeasurable (fun y : Space n =>
      (L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)) volume := by
    unfold L_eps
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : Space n) R)]
  refine IntegrableOn.union ?_ ?_
  · -- Near 0: |Δ₂| / ‖y‖^(n+s) ≤ (7 / ε^2) * ‖y‖^(-(n+s-2))
    have hball := integrableOn_ball_norm_rpow hn (α := (n : ℝ) + s - 2) (by linarith) hR
    refine (hball.const_mul (7 / ε ^ 2)).mono' hmeas.restrict ?_
    have : Nontrivial (Space n) := nontrivial_space hn
    have hne : ∀ᵐ y : Space n ∂volume.restrict (Metric.ball 0 R), y ≠ 0 := by
      rw [ae_restrict_iff' measurableSet_ball]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Space n))] with y hy _
      exact hy
    filter_upwards [ae_restrict_mem measurableSet_ball, hne] with y hy hy0
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hy_sq : ‖y‖ ^ 2 ≤ (‖x‖ ^ 2 + ε ^ 2) / 8 := by
      have : ‖y‖ ^ 2 ≤ ε ^ 2 / 9 := by
        have h1 : ‖y‖ ≤ ε / 3 := hy.le
        nlinarith [norm_nonneg y]
      nlinarith [sq_nonneg ‖x‖, sq_nonneg ε]
    have hd := L_eps_second_diff_bound (ε := ε) x y (by positivity) hy_sq
    have hdiv : 7 * ‖y‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤ (7 / ε ^ 2) * ‖y‖ ^ 2 := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hε)
        (by linarith [sq_nonneg ‖x‖])
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hyn _)]
    have hpow : ‖y‖ ^ 2 / ‖y‖ ^ ((n : ℝ) + s) = ‖y‖ ^ (-((n : ℝ) + s - 2)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hyn.le, ← Real.rpow_natCast ‖y‖ 2,
        ← Real.rpow_add hyn]
      congr 1; push_cast; ring
    calc
      |L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2| / ‖y‖ ^ ((n : ℝ) + s)
        ≤ ((7 / ε ^ 2) * ‖y‖ ^ 2) / ‖y‖ ^ ((n : ℝ) + s) :=
          div_le_div_of_nonneg_right (hd.trans hdiv) (by positivity)
      _ = (7 / ε ^ 2) * (‖y‖ ^ 2 / ‖y‖ ^ ((n : ℝ) + s)) := by ring
      _ = (7 / ε ^ 2) * ‖y‖ ^ (-((n : ℝ) + s - 2)) := by rw [hpow]
  · -- Outside ball 0 R: dominated by C1 * ‖y‖^(-(n+s)) + C2 * log(1+‖y‖) * ‖y‖^(-(n+s))
    have h1 := integrableOn_compl_ball_norm_rpow (n := n) (α := (n : ℝ) + s) (by linarith) hR
    have h2 := integrableOn_compl_ball_log_mul_norm_rpow (n := n) (α := (n : ℝ) + s) (by linarith) hR
    set C0 : ℝ := 2 * (|Real.log ε| + Real.log (1 + ε)) + 2 * Real.log (1 + ‖x‖)
    refine ((h1.const_mul C0).add (h2.const_mul 1)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
    have hyn : 0 < ‖y‖ := lt_of_lt_of_le hR hy
    have hlog_add : ∀ z : Space n, Real.log (1 + ‖z‖) ≤ Real.log (1 + ‖x‖) + Real.log (1 + ‖z - x‖) := by
      intro z
      have htri : 1 + ‖z‖ ≤ (1 + ‖x‖) * (1 + ‖z - x‖) := by
        have h' : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by
          simpa using norm_add_le x (z - x)
        nlinarith [norm_nonneg x, norm_nonneg (z - x)]
      calc
        Real.log (1 + ‖z‖) ≤ Real.log ((1 + ‖x‖) * (1 + ‖z - x‖)) :=
          Real.log_le_log (by positivity) htri
        _ = Real.log (1 + ‖x‖) + Real.log (1 + ‖z - x‖) :=
          Real.log_mul (by positivity) (by positivity)
    have hb0 := L_eps_abs_bound hε x
    have hb1 : |L_eps ε (x + y)| ≤ |Real.log ε| + Real.log (1 + ε) + Real.log (1 + ‖x‖) + Real.log (1 + ‖y‖) := by
      have h := L_eps_abs_bound hε (x + y)
      have hl := hlog_add (x + y)
      simp only [add_sub_cancel_left] at hl
      linarith
    have hb2 : |L_eps ε (x - y)| ≤ |Real.log ε| + Real.log (1 + ε) + Real.log (1 + ‖x‖) + Real.log (1 + ‖y‖) := by
      have h := L_eps_abs_bound hε (x - y)
      have hl := hlog_add (x - y)
      have hnorm : ‖x - y - x‖ = ‖y‖ := by
        rw [show x - y - x = -y by abel, norm_neg]
      rw [hnorm] at hl
      linarith
    have hnum : |L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2| ≤ C0 + Real.log (1 + ‖y‖) := by
      have htri1 : |L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2| ≤
          |L_eps ε x| + (|L_eps ε (x + y)| + |L_eps ε (x - y)|) / 2 := by
        calc
          _ ≤ |L_eps ε x| + |(L_eps ε (x + y) + L_eps ε (x - y)) / 2| := abs_sub _ _
          _ = |L_eps ε x| + |L_eps ε (x + y) + L_eps ε (x - y)| / 2 := by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ |L_eps ε x| + (|L_eps ε (x + y)| + |L_eps ε (x - y)|) / 2 := by
              linarith [abs_add_le (L_eps ε (x + y)) (L_eps ε (x - y))]
      dsimp only [C0]
      linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hyn _)]
    calc
      |L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2| / ‖y‖ ^ ((n : ℝ) + s)
        ≤ (C0 + Real.log (1 + ‖y‖)) / ‖y‖ ^ ((n : ℝ) + s) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = C0 * ‖y‖ ^ (-((n : ℝ) + s)) + 1 * (Real.log (1 + ‖y‖) * ‖y‖ ^ (-((n : ℝ) + s))) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hyn.le]; ring

-- Auxiliary exponential difference inequality
lemma abs_exp_sub_exp_div_le {a b c u : ℝ} (ha : c ≤ a) (hb : c ≤ b) (hu : 0 < u) :
    |Real.exp (-a * u) - Real.exp (-b * u)| / u ≤ |a - b| * Real.exp (-c * u) := by
  wlog hab : a ≤ b generalizing a b
  · push Not at hab
    have h := this hb ha hab.le
    rw [abs_sub_comm (Real.exp (-a * u)), abs_sub_comm a b]
    exact h
  have hge : Real.exp (-b * u) ≤ Real.exp (-a * u) := Real.exp_le_exp.mpr (by nlinarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonpos (sub_nonpos.mpr hab)]
  have h1 : Real.exp (-a * u) - Real.exp (-b * u) =
      Real.exp (-a * u) * (1 - Real.exp (-(b - a) * u)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2; ring
  have h2 : 1 - Real.exp (-(b - a) * u) ≤ (b - a) * u := by
    have := Real.add_one_le_exp (-(b - a) * u)
    linarith
  have h3 : Real.exp (-a * u) ≤ Real.exp (-c * u) := Real.exp_le_exp.mpr (by nlinarith)
  rw [div_le_iff₀ hu, h1]
  calc
    Real.exp (-a * u) * (1 - Real.exp (-(b - a) * u))
      ≤ Real.exp (-c * u) * ((b - a) * u) :=
        mul_le_mul h3 h2 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) (Real.exp_nonneg _)
    _ = -(a - b) * Real.exp (-c * u) * u := by ring

lemma integrable_gaussian_nD_poly {n : ℕ} {v : ℝ} (hv : 0 < v) (C0 C1 C2 : ℝ) :
    Integrable (fun y : Space n => Real.exp (-v * ‖y‖ ^ 2) * (C0 + C1 * ‖y‖ + C2 * ‖y‖ ^ 2)) volume := by
  have hgauss : Integrable (fun y : Space n => Real.exp (-(v / 2) * ‖y‖ ^ 2)) volume := by
    have h1 : Integrable (fun y : Fin n → ℝ => ∏ i : Fin n, Real.exp (-(v / 2) * (y i) ^ 2))
        (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) :=
      Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq (by linarith)
    have h2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding |>.mpr h1
    refine h2.congr ?_
    filter_upwards with y
    dsimp only [Function.comp_def]
    rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 2
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  set M : ℝ := |C0| + |C1| + (|C1| + |C2|) * (2 / v)
  refine (hgauss.const_mul M).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hpoly : |C0 + C1 * ‖y‖ + C2 * ‖y‖ ^ 2| ≤ (|C0| + |C1|) + (|C1| + |C2|) * ‖y‖ ^ 2 := by
    have hnorm : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
    have htri : |C0 + C1 * ‖y‖ + C2 * ‖y‖ ^ 2| ≤ |C0| + |C1| * ‖y‖ + |C2| * ‖y‖ ^ 2 := by
      calc
        |C0 + C1 * ‖y‖ + C2 * ‖y‖ ^ 2|
          ≤ |C0 + C1 * ‖y‖| + |C2 * ‖y‖ ^ 2| := abs_add_le _ _
        _ ≤ |C0| + |C1 * ‖y‖| + |C2 * ‖y‖ ^ 2| := by linarith [abs_add_le C0 (C1 * ‖y‖)]
        _ = |C0| + |C1| * ‖y‖ + |C2| * ‖y‖ ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg y), abs_of_nonneg (sq_nonneg ‖y‖)]
    nlinarith [abs_nonneg C1]
  have hexp : 1 + (v / 2) * ‖y‖ ^ 2 ≤ Real.exp ((v / 2) * ‖y‖ ^ 2) := by
    linarith [Real.add_one_le_exp ((v / 2) * ‖y‖ ^ 2)]
  have hsq_le : ‖y‖ ^ 2 ≤ (2 / v) * Real.exp ((v / 2) * ‖y‖ ^ 2) := by
    have : (v / 2) * ‖y‖ ^ 2 ≤ Real.exp ((v / 2) * ‖y‖ ^ 2) := by linarith
    have hv' : 0 < 2 / v := by positivity
    calc
      ‖y‖ ^ 2 = (2 / v) * ((v / 2) * ‖y‖ ^ 2) := by field_simp
      _ ≤ (2 / v) * Real.exp ((v / 2) * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left this hv'.le
  have h1_le : (1 : ℝ) ≤ Real.exp ((v / 2) * ‖y‖ ^ 2) := by
    have : 0 ≤ (v / 2) * ‖y‖ ^ 2 := by positivity
    linarith
  have hcomb : Real.exp (-v * ‖y‖ ^ 2) * Real.exp ((v / 2) * ‖y‖ ^ 2) =
      Real.exp (-(v / 2) * ‖y‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hM : (|C0| + |C1|) + (|C1| + |C2|) * ‖y‖ ^ 2 ≤ M * Real.exp ((v / 2) * ‖y‖ ^ 2) := by
    dsimp only [M]
    have hnn1 : 0 ≤ |C0| + |C1| := by positivity
    have hnn2 : 0 ≤ |C1| + |C2| := by positivity
    nlinarith
  calc
    Real.exp (-v * ‖y‖ ^ 2) * |C0 + C1 * ‖y‖ + C2 * ‖y‖ ^ 2|
      ≤ Real.exp (-v * ‖y‖ ^ 2) * (M * Real.exp ((v / 2) * ‖y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hpoly.trans hM) (Real.exp_nonneg _)
    _ = M * (Real.exp (-v * ‖y‖ ^ 2) * Real.exp ((v / 2) * ‖y‖ ^ 2)) := by ring
    _ = M * Real.exp (-(v / 2) * ‖y‖ ^ 2) := by rw [hcomb]

-- Step 4b: inner Gaussian-weighted integral of L_eps x - L_eps (x + y)
lemma integral_gaussian_L_eps_sub {n : ℕ} {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε) (x : Space n) :
    (∫ y : Space n, (L_eps ε x - L_eps ε (x + y)) * Real.exp (-v * ‖y‖ ^ 2)) =
      (1 / 2 : ℝ) * Real.pi ^ ((n : ℝ) / 2) * v ^ (-(n : ℝ) / 2) *
        ∫ τ in Ioi (0 : ℝ), τ⁻¹ *
          ((1 + τ) ^ (-(n : ℝ) / 2) * Real.exp (-v * τ * (ε ^ 2 + ‖x‖ ^ 2 / (1 + τ))) -
            Real.exp (-v * τ * (ε ^ 2 + ‖x‖ ^ 2))) := by
  have hfrul : ∀ y : Space n, (L_eps ε x - L_eps ε (x + y)) * Real.exp (-v * ‖y‖ ^ 2) =
      (1 / 2 : ℝ) * ∫ u in Ioi (0 : ℝ), Real.exp (-v * ‖y‖ ^ 2) *
        ((Real.exp (-(‖x + y‖ ^ 2 + ε ^ 2) * u) - Real.exp (-(‖x‖ ^ 2 + ε ^ 2) * u)) / u) := by
    intro y
    unfold L_eps
    have hf := frullani_log_sub (a := ‖x + y‖ ^ 2 + ε ^ 2) (b := ‖x‖ ^ 2 + ε ^ 2)
      (by positivity) (by positivity)
    rw [show (1 / 2 : ℝ) * Real.log (‖x‖ ^ 2 + ε ^ 2) - (1 / 2 : ℝ) * Real.log (‖x + y‖ ^ 2 + ε ^ 2) =
        (1 / 2 : ℝ) * (Real.log (‖x‖ ^ 2 + ε ^ 2) - Real.log (‖x + y‖ ^ 2 + ε ^ 2)) by ring,
      hf, mul_comm _ (Real.exp (-v * ‖y‖ ^ 2)), ← mul_assoc, mul_comm (Real.exp (-v * ‖y‖ ^ 2)),
      mul_assoc, ← integral_const_mul]
  simp_rw [hfrul]
  rw [integral_const_mul]
  -- Joint integrability on Space n × Ioi 0
  let H : Space n → ℝ → ℝ := fun y u =>
    Real.exp (-v * ‖y‖ ^ 2) *
      ((Real.exp (-(‖x + y‖ ^ 2 + ε ^ 2) * u) - Real.exp (-(‖x‖ ^ 2 + ε ^ 2) * u)) / u)
  have hH_bound : ∀ y : Space n, ∀ u : ℝ, 0 < u →
      ‖H y u‖ ≤ (Real.exp (-v * ‖y‖ ^ 2) * (0 + (2 * ‖x‖) * ‖y‖ + 1 * ‖y‖ ^ 2)) *
        Real.exp (-ε ^ 2 * u) := by
    intro y u hu
    dsimp only [H]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hu]
    have hexp := abs_exp_sub_exp_div_le (a := ‖x + y‖ ^ 2 + ε ^ 2) (b := ‖x‖ ^ 2 + ε ^ 2)
      (c := ε ^ 2) (by linarith [sq_nonneg ‖x + y‖]) (by linarith [sq_nonneg ‖x‖]) hu
    have hdiff : |(‖x + y‖ ^ 2 + ε ^ 2) - (‖x‖ ^ 2 + ε ^ 2)| ≤ 2 * ‖x‖ * ‖y‖ + ‖y‖ ^ 2 := by
      have h1 : (‖x + y‖ ^ 2 + ε ^ 2) - (‖x‖ ^ 2 + ε ^ 2) = ‖x + y‖ ^ 2 - ‖x‖ ^ 2 := by ring
      rw [h1, show ‖x + y‖ ^ 2 - ‖x‖ ^ 2 = (‖x + y‖ - ‖x‖) * (‖x + y‖ + ‖x‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have ha : |‖x + y‖ - ‖x‖| ≤ ‖y‖ := by
        simpa using abs_norm_sub_norm_le (x + y) x
      have hb : ‖x + y‖ + ‖x‖ ≤ 2 * ‖x‖ + ‖y‖ := by
        linarith [norm_add_le x y]
      calc
        |‖x + y‖ - ‖x‖| * (‖x + y‖ + ‖x‖) ≤ ‖y‖ * (2 * ‖x‖ + ‖y‖) :=
          mul_le_mul ha hb (by positivity) (norm_nonneg y)
        _ = 2 * ‖x‖ * ‖y‖ + ‖y‖ ^ 2 := by ring
    calc
      Real.exp (-v * ‖y‖ ^ 2) * (|Real.exp (-(‖x + y‖ ^ 2 + ε ^ 2) * u) -
          Real.exp (-(‖x‖ ^ 2 + ε ^ 2) * u)| / u)
        ≤ Real.exp (-v * ‖y‖ ^ 2) * ((2 * ‖x‖ * ‖y‖ + ‖y‖ ^ 2) * Real.exp (-ε ^ 2 * u)) :=
          mul_le_mul_of_nonneg_left (hexp.trans (mul_le_mul_of_nonneg_right hdiff (Real.exp_nonneg _)))
            (Real.exp_nonneg _)
      _ = (Real.exp (-v * ‖y‖ ^ 2) * (0 + 2 * ‖x‖ * ‖y‖ + 1 * ‖y‖ ^ 2)) * Real.exp (-ε ^ 2 * u) := by
          ring
  have hprod_int : Integrable (Function.uncurry H) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have h1 : Integrable (fun y : Space n =>
        Real.exp (-v * ‖y‖ ^ 2) * (0 + (2 * ‖x‖) * ‖y‖ + 1 * ‖y‖ ^ 2)) volume :=
      integrable_gaussian_nD_poly hv 0 (2 * ‖x‖) 1
    have h2 : IntegrableOn (fun u : ℝ => Real.exp (-ε ^ 2 * u)) (Ioi 0) := by
      have := integrableOn_Ioi_rpow_mul_exp (sq_pos_of_pos hε) zero_lt_one
      exact this.congr_fun (fun u _ => by simp) measurableSet_Ioi
    refine (h1.mul_prod h2).mono' ?_ ?_
    · have hmeas : Measurable (Function.uncurry H) := by
        unfold Function.uncurry H; fun_prop
      exact hmeas.aestronglyMeasurable
    · rw [Measure.ae_prod_iff_ae_ae (by
        have hmeas : Measurable (Function.uncurry H) := by unfold Function.uncurry H; fun_prop
        exact measurableSet_le hmeas.norm (by fun_prop))]
      filter_upwards with y
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hH_bound y u hu
  change (1 / 2 : ℝ) * (∫ y : Space n, ∫ u in Ioi (0 : ℝ), H y u) = _
  rw [MeasureTheory.integral_integral_swap hprod_int]
  -- Evaluate inner y-integral for each u > 0
  have hinner : EqOn (fun u : ℝ => ∫ y : Space n, H y u)
      (fun u : ℝ => u⁻¹ * Real.exp (-ε ^ 2 * u) *
        ((Real.pi / (v + u)) ^ ((n : ℝ) / 2) * Real.exp (-(u * v / (v + u)) * ‖x‖ ^ 2) -
          (Real.pi / v) ^ ((n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 * u))) (Ioi 0) := by
    intro u hu
    have hu0 : 0 < u := hu
    have hrewrite : (fun y : Space n => H y u) =
        (fun y : Space n => (u⁻¹ * Real.exp (-ε ^ 2 * u)) *
          (Real.exp (-v * ‖y‖ ^ 2 - u * ‖x + y‖ ^ 2) -
            Real.exp (-‖x‖ ^ 2 * u) * Real.exp (-v * ‖y‖ ^ 2))) := by
      funext y
      dsimp only [H]
      have h1 : Real.exp (-v * ‖y‖ ^ 2) * Real.exp (-(‖x + y‖ ^ 2 + ε ^ 2) * u) =
          Real.exp (-ε ^ 2 * u) * Real.exp (-v * ‖y‖ ^ 2 - u * ‖x + y‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-v * ‖y‖ ^ 2) * Real.exp (-(‖x‖ ^ 2 + ε ^ 2) * u) =
          Real.exp (-ε ^ 2 * u) * (Real.exp (-‖x‖ ^ 2 * u) * Real.exp (-v * ‖y‖ ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [div_eq_mul_inv, mul_sub, mul_comm _ u⁻¹, ← mul_assoc, mul_comm _ u⁻¹,
        mul_sub, mul_assoc u⁻¹, mul_assoc u⁻¹, h1, h2]
      ring
    dsimp only
    rw [hrewrite, integral_const_mul]
    congr 1
    have hint1 : Integrable (fun y : Space n => Real.exp (-v * ‖y‖ ^ 2 - u * ‖x + y‖ ^ 2)) volume := by
      have hgauss := integrable_gaussian_nD_poly (n := n) hv 1 0 0
      refine hgauss.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hle : Real.exp (-v * ‖y‖ ^ 2 - u * ‖x + y‖ ^ 2) ≤ Real.exp (-v * ‖y‖ ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖x + y‖])
      simpa using hle
    have hint2 : Integrable (fun y : Space n => Real.exp (-‖x‖ ^ 2 * u) * Real.exp (-v * ‖y‖ ^ 2)) volume := by
      have hgauss : Integrable (fun y : Space n => Real.exp (-v * ‖y‖ ^ 2)) volume := by
        simpa using integrable_gaussian_nD_poly (n := n) hv 1 0 0
      exact hgauss.const_mul (Real.exp (-‖x‖ ^ 2 * u))
    rw [integral_sub hint1 hint2, integral_const_mul,
      integral_gaussian_shift_nD hv hu0 x, integral_gaussian_nD hv]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  -- Change variable u = v * tau
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => u⁻¹ * Real.exp (-ε ^ 2 * u) *
      ((Real.pi / (v + u)) ^ ((n : ℝ) / 2) * Real.exp (-(u * v / (v + u)) * ‖x‖ ^ 2) -
        (Real.pi / v) ^ ((n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 * u))) 0 hv
  simp only [mul_zero, smul_eq_mul] at hsub
  have hvne : v ≠ 0 := hv.ne'
  have hsub' : (∫ u in Ioi (0 : ℝ), u⁻¹ * Real.exp (-ε ^ 2 * u) *
      ((Real.pi / (v + u)) ^ ((n : ℝ) / 2) * Real.exp (-(u * v / (v + u)) * ‖x‖ ^ 2) -
        (Real.pi / v) ^ ((n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 * u))) =
      v * ∫ τ in Ioi (0 : ℝ), (v * τ)⁻¹ * Real.exp (-ε ^ 2 * (v * τ)) *
        ((Real.pi / (v + v * τ)) ^ ((n : ℝ) / 2) * Real.exp (-((v * τ) * v / (v + v * τ)) * ‖x‖ ^ 2) -
          (Real.pi / v) ^ ((n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 * (v * τ))) := by
    have := congrArg (fun z => v * z) hsub
    simpa [← mul_assoc, mul_inv_cancel₀ hvne] using this.symm
  rw [hsub', ← integral_const_mul]
  have hsimp : EqOn
      (fun τ : ℝ => v * ((v * τ)⁻¹ * Real.exp (-ε ^ 2 * (v * τ)) *
        ((Real.pi / (v + v * τ)) ^ ((n : ℝ) / 2) * Real.exp (-((v * τ) * v / (v + v * τ)) * ‖x‖ ^ 2) -
          (Real.pi / v) ^ ((n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 * (v * τ)))))
      (fun τ : ℝ => (Real.pi ^ ((n : ℝ) / 2) * v ^ (-(n : ℝ) / 2)) *
        (τ⁻¹ * ((1 + τ) ^ (-(n : ℝ) / 2) * Real.exp (-v * τ * (ε ^ 2 + ‖x‖ ^ 2 / (1 + τ))) -
          Real.exp (-v * τ * (ε ^ 2 + ‖x‖ ^ 2))))) (Ioi 0) := by
    intro τ hτ
    have hτ0 : 0 < τ := hτ
    have h1τ : 0 < 1 + τ := by linarith
    have hp1 : (Real.pi / v) ^ ((n : ℝ) / 2) = Real.pi ^ ((n : ℝ) / 2) * v ^ (-(n : ℝ) / 2) := by
      rw [Real.div_rpow Real.pi_pos.le hv.le, div_eq_mul_inv, ← Real.rpow_neg hv.le, neg_div]
    have hp2 : (Real.pi / (v + v * τ)) ^ ((n : ℝ) / 2) =
        Real.pi ^ ((n : ℝ) / 2) * v ^ (-(n : ℝ) / 2) * (1 + τ) ^ (-(n : ℝ) / 2) := by
      rw [show v + v * τ = v * (1 + τ) by ring, Real.div_rpow Real.pi_pos.le (by positivity),
        Real.mul_rpow hv.le h1τ.le, div_eq_mul_inv, mul_inv,
        ← Real.rpow_neg hv.le, ← Real.rpow_neg h1τ.le]
      simp_rw [neg_div]
      ring
    have he1 : Real.exp (-ε ^ 2 * (v * τ)) * Real.exp (-((v * τ) * v / (v + v * τ)) * ‖x‖ ^ 2) =
        Real.exp (-v * τ * (ε ^ 2 + ‖x‖ ^ 2 / (1 + τ))) := by
      rw [← Real.exp_add]
      congr 1
      have h1τne : 1 + τ ≠ 0 := h1τ.ne'
      field_simp [hvne, h1τne]
      ring
    have he2 : Real.exp (-ε ^ 2 * (v * τ)) * Real.exp (-‖x‖ ^ 2 * (v * τ)) =
        Real.exp (-v * τ * (ε ^ 2 + ‖x‖ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hv_inv : v * (v * τ)⁻¹ = τ⁻¹ := by field_simp [hvne]
    dsimp only
    rw [hp1, hp2]
    calc
      v * ((v * τ)⁻¹ * Real.exp (-ε ^ 2 * (v * τ)) *
          (Real.pi ^ ((n : ℝ) / 2) * v ^ (-(n : ℝ) / 2) * (1 + τ) ^ (-(n : ℝ) / 2) *
            Real.exp (-((v * τ) * v / (v + v * τ)) * ‖x‖ ^ 2) -
          Real.pi ^ ((n : ℝ) / 2) * v ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 * (v * τ))))
        = (v * (v * τ)⁻¹) * (Real.pi ^ ((n : ℝ) / 2) * v ^ (-(n : ℝ) / 2)) *
          ((1 + τ) ^ (-(n : ℝ) / 2) *
              (Real.exp (-ε ^ 2 * (v * τ)) * Real.exp (-((v * τ) * v / (v + v * τ)) * ‖x‖ ^ 2)) -
            (Real.exp (-ε ^ 2 * (v * τ)) * Real.exp (-‖x‖ ^ 2 * (v * τ)))) := by ring
      _ = (Real.pi ^ ((n : ℝ) / 2) * v ^ (-(n : ℝ) / 2)) *
          (τ⁻¹ * ((1 + τ) ^ (-(n : ℝ) / 2) * Real.exp (-v * τ * (ε ^ 2 + ‖x‖ ^ 2 / (1 + τ))) -
            Real.exp (-v * τ * (ε ^ 2 + ‖x‖ ^ 2)))) := by
        rw [hv_inv, he1, he2]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsimp, integral_const_mul]
  ring

-- Step 4d: 1D change of variables + integration by parts connecting tau-integral to K_integrand
lemma integral_tau_eq_K_integrand (n : ℕ) {s ε : ℝ} (hn : 1 ≤ n) (hs0 : 0 < s) (hs2 : s < 2)
    (hε : 0 < ε) (r : ℝ) :
    (∫ τ in Ioi (0 : ℝ), τ ^ (-1 - s / 2) *
        ((1 + τ) ^ (-(n : ℝ) / 2) * (ε ^ 2 + r ^ 2 / (1 + τ)) ^ (-s / 2) -
          (ε ^ 2 + r ^ 2) ^ (-s / 2))) =
      -(2 / s) * ∫ t in Ioo (0 : ℝ) 1, K_integrand n s ε r t := by
  -- Change of variables τ = (1 - t) / t for t ∈ Ioo 0 1
  let f : ℝ → ℝ := fun t => (1 - t) / t
  have himage : f '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    ext τ
    simp only [mem_image, mem_Ioo, mem_Ioi, f]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact div_pos (by linarith) ht0
    · intro hτ
      refine ⟨(1 + τ)⁻¹, ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩, ?_⟩
      have hne : 1 + τ ≠ 0 := by linarith
      field_simp [hne]
      ring
  have hinj : InjOn f (Ioo (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ h
    dsimp only [f] at h
    have h1 : t₁ ≠ 0 := ht₁.1.ne'
    have h2 : t₂ ≠ 0 := ht₂.1.ne'
    field_simp [h1, h2] at h
    linarith
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt f (-(t ^ 2)⁻¹) (Ioo 0 1) t := by
    intro t ht
    have htne : t ≠ 0 := ht.1.ne'
    have h1 : HasDerivAt (fun z : ℝ => (1 - z) / z) (-(t ^ 2)⁻¹) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div (hasDerivAt_id t) htne
      refine this.congr_deriv ?_
      simp only [id_eq, Pi.sub_apply]
      field_simp [htne]
      ring
    exact h1.hasDerivWithinAt
  rw [← himage, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  -- Rewrite integrand in t
  let U : ℝ → ℝ := fun t => (2 / s) * (t / (1 - t)) ^ (s / 2)
  let V : ℝ → ℝ := fun t =>
    t ^ ((n : ℝ) / 2) * (ε ^ 2 + t * r ^ 2) ^ (-s / 2) - (ε ^ 2 + r ^ 2) ^ (-s / 2)
  let U' : ℝ → ℝ := fun t => t ^ (s / 2 - 1) * (1 - t) ^ (-1 - s / 2)
  have hrew : EqOn
      (fun t : ℝ => |-(t ^ 2)⁻¹| • (f t ^ (-1 - s / 2) *
        ((1 + f t) ^ (-(n : ℝ) / 2) * (ε ^ 2 + r ^ 2 / (1 + f t)) ^ (-s / 2) -
          (ε ^ 2 + r ^ 2) ^ (-s / 2))))
      (fun t : ℝ => U' t * V t) (Ioo 0 1) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have htne : t ≠ 0 := ht0.ne'
    simp only [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht0))]
    have h1f : 1 + f t = t⁻¹ := by dsimp only [f]; field_simp [htne]; ring
    have hp1 : (t⁻¹) ^ (-(n : ℝ) / 2) = t ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_mul ht0.le]
      congr 1; ring
    have hp2 : (t ^ 2)⁻¹ * ((1 - t) / t) ^ (-1 - s / 2) = U' t := by
      dsimp only [U']
      rw [Real.div_rpow h1t.le ht0.le, div_eq_mul_inv, ← Real.rpow_neg ht0.le,
        ← Real.rpow_natCast t 2, ← Real.rpow_neg ht0.le, mul_comm ((t ^ (-((2 : ℕ) : ℝ)))),
        mul_assoc, ← Real.rpow_add ht0, mul_comm]
      congr 2; push_cast; ring
    dsimp only [V]
    rw [h1f, hp1, div_inv_eq_mul, mul_comm (r ^ 2) t, ← mul_assoc]
    dsimp only [f]
    rw [hp2]
  rw [setIntegral_congr_fun measurableSet_Ioo hrew]
  -- Derivatives of U and V on Ioo 0 1
  have hU_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt U (U' t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hq : HasDerivAt (fun z : ℝ => z / (1 - z)) (1 / (1 - t) ^ 2) t := by
      have := (hasDerivAt_id t).div ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)) h1t.ne'
      refine this.congr_deriv ?_
      have hne : 1 - t ≠ 0 := h1t.ne'
      simp only [id_eq, Pi.sub_apply]
      field_simp [hne]; ring
    have hpow := (hq.rpow_const (Or.inl (div_pos ht0 h1t).ne') (p := s / 2)).const_mul (2 / s)
    refine hpow.congr_deriv ?_
    dsimp only [U']
    have hdiv_r : (t / (1 - t)) ^ (s / 2 - 1) = t ^ (s / 2 - 1) * (1 - t) ^ (-(s / 2 - 1)) := by
      rw [Real.div_rpow ht0.le h1t.le, div_eq_mul_inv, ← Real.rpow_neg h1t.le]
    have hsq_r : 1 / (1 - t) ^ 2 = (1 - t) ^ (-((2 : ℕ) : ℝ)) := by
      rw [one_div, ← Real.rpow_natCast (1 - t) 2, ← Real.rpow_neg h1t.le]
    rw [hdiv_r, hsq_r]
    have hsne : s ≠ 0 := hs0.ne'
    have h1t_comb : (1 - t) ^ (-(s / 2 - 1)) * (1 - t) ^ (-((2 : ℕ) : ℝ)) = (1 - t) ^ (-1 - s / 2) := by
      rw [← Real.rpow_add h1t]; congr 1; push_cast; ring
    calc
      2 / s * ((1 - t) ^ (-((2 : ℕ) : ℝ)) * (s / 2) * (t ^ (s / 2 - 1) * (1 - t) ^ (-(s / 2 - 1))))
        = (2 / s * (s / 2)) * t ^ (s / 2 - 1) *
            ((1 - t) ^ (-(s / 2 - 1)) * (1 - t) ^ (-((2 : ℕ) : ℝ))) := by ring
      _ = t ^ (s / 2 - 1) * (1 - t) ^ (-1 - s / 2) := by
          rw [h1t_comb, show 2 / s * (s / 2) = 1 by field_simp [hsne], one_mul]
  let V' : ℝ → ℝ := fun t =>
    t ^ ((n : ℝ) / 2 - 1) * (ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) *
      (((n : ℝ) / 2) * ε ^ 2 + (((n : ℝ) - s) / 2) * t * r ^ 2)
  have hV_deriv : ∀ t : ℝ, 0 < t → HasDerivAt V (V' t) t := by
    intro t ht0
    have hbase : 0 < ε ^ 2 + t * r ^ 2 := by positivity
    have h1 : HasDerivAt (fun z : ℝ => z ^ ((n : ℝ) / 2))
        (((n : ℝ) / 2) * t ^ ((n : ℝ) / 2 - 1)) t := by
      simpa using (hasDerivAt_id t).rpow_const (Or.inl ht0.ne') (p := (n : ℝ) / 2)
    have h2 : HasDerivAt (fun z : ℝ => (ε ^ 2 + z * r ^ 2) ^ (-s / 2))
        ((-s / 2) * (ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) * r ^ 2) t := by
      have ha : HasDerivAt (fun z : ℝ => ε ^ 2 + z * r ^ 2) (r ^ 2) t := by
        simpa using ((hasDerivAt_id t).mul_const (r ^ 2)).const_add (ε ^ 2)
      exact (ha.rpow_const (Or.inl hbase.ne') (p := -s / 2)).congr_deriv (by ring)
    have h3 := (h1.mul h2).sub (hasDerivAt_const t ((ε ^ 2 + r ^ 2) ^ (-s / 2)))
    refine h3.congr_deriv ?_
    dsimp only [V']
    have ht_split : t ^ ((n : ℝ) / 2) = t ^ ((n : ℝ) / 2 - 1) * t := by
      conv_rhs => rhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht0]; congr 1; ring
    have hb_split : (ε ^ 2 + t * r ^ 2) ^ (-s / 2) =
        (ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) * (ε ^ 2 + t * r ^ 2) := by
      conv_rhs => rhs; rw [← Real.rpow_one (ε ^ 2 + t * r ^ 2)]
      rw [← Real.rpow_add hbase]; congr 1; ring
    rw [ht_split, hb_split]
    ring
  have hUV'_eq : EqOn (fun t : ℝ => U t * V' t)
      (fun t : ℝ => (2 / s) * K_integrand n s ε r t) (Ioo 0 1) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hdiv_r : (t / (1 - t)) ^ (s / 2) = t ^ (s / 2) * (1 - t) ^ (-(s / 2)) := by
      rw [Real.div_rpow ht0.le h1t.le, div_eq_mul_inv, ← Real.rpow_neg h1t.le]
    dsimp only [U, V', K_integrand]
    rw [hdiv_r]
    have ht_comb : t ^ (s / 2) * t ^ ((n : ℝ) / 2 - 1) = t ^ (((n : ℝ) + s) / 2 - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    calc
      2 / s * (t ^ (s / 2) * (1 - t) ^ (-(s / 2))) *
          (t ^ ((n : ℝ) / 2 - 1) * (ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) *
            ((n : ℝ) / 2 * ε ^ 2 + ((n : ℝ) - s) / 2 * t * r ^ 2))
        = 2 / s * ((1 - t) ^ (-s / 2) * (t ^ (s / 2) * t ^ ((n : ℝ) / 2 - 1)) *
            (ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) *
            ((n : ℝ) / 2 * ε ^ 2 + ((n : ℝ) - s) / 2 * t * r ^ 2)) := by
          rw [neg_div]; ring
      _ = 2 / s * ((1 - t) ^ (-s / 2) * t ^ (((n : ℝ) + s) / 2 - 1) *
            (ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) *
            ((n : ℝ) / 2 * ε ^ 2 + ((n : ℝ) - s) / 2 * t * r ^ 2)) := by
          rw [ht_comb]
  -- Integrability of U' * V and K_integrand on Ioo 0 1
  have hK_int : IntegrableOn (fun t : ℝ => K_integrand n s ε r t) (Ioo 0 1) := by
    have hbeta : IntegrableOn (fun t : ℝ => t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2)) (Ioo 0 1) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      simpa [show (1 - s / 2) - 1 = -s / 2 by ring] using
        integrableOn_Ioo_beta hn_pos (show 0 < 1 - s / 2 by linarith)
    refine (hbeta.const_mul (((n : ℝ) + s) * ε ^ (-s))).mono'
      (by unfold K_integrand; fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hbase : 0 < ε ^ 2 + t * r ^ 2 := by positivity
    rw [Real.norm_eq_abs]
    unfold K_integrand
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1t _),
      abs_of_pos (Real.rpow_pos_of_pos ht0 _), abs_of_pos (Real.rpow_pos_of_pos hbase _)]
    have hlin : |(n : ℝ) / 2 * ε ^ 2 + ((n : ℝ) - s) / 2 * t * r ^ 2| ≤
        ((n : ℝ) + s) * (ε ^ 2 + t * r ^ 2) := by
      have h1 : |(n : ℝ) / 2 * ε ^ 2| ≤ ((n : ℝ) + s) * ε ^ 2 := by
        rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg ε, Nat.cast_nonneg (α := ℝ) n]
      have h2 : |((n : ℝ) - s) / 2 * t * r ^ 2| ≤ ((n : ℝ) + s) * (t * r ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos ht0, abs_of_nonneg (sq_nonneg r)]
        have hns : |((n : ℝ) - s) / 2| ≤ (n : ℝ) + s := by
          rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
        have htr : 0 ≤ t * r ^ 2 := by positivity
        calc
          |((n : ℝ) - s) / 2| * t * r ^ 2 = |((n : ℝ) - s) / 2| * (t * r ^ 2) := by ring
          _ ≤ ((n : ℝ) + s) * (t * r ^ 2) := mul_le_mul_of_nonneg_right hns htr
      calc
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add h1 h2
        _ = _ := by ring
    have hpow : (ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) * (ε ^ 2 + t * r ^ 2) ≤ ε ^ (-s) := by
      conv_lhs => rhs; rw [← Real.rpow_one (ε ^ 2 + t * r ^ 2)]
      rw [← Real.rpow_add hbase, show -s / 2 - 1 + 1 = -s / 2 by ring]
      calc
        (ε ^ 2 + t * r ^ 2) ^ (-s / 2) ≤ (ε ^ 2) ^ (-s / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) (by nlinarith [sq_nonneg r]) (by linarith)
        _ = ε ^ (-s) := by
          rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; congr 1; push_cast; ring
    have ht_le : t ^ (((n : ℝ) + s) / 2 - 1) ≤ t ^ ((n : ℝ) / 2 - 1) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht.2.le (by linarith)
    calc
      (1 - t) ^ (-s / 2) * t ^ (((n : ℝ) + s) / 2 - 1) * (ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) *
          |(n : ℝ) / 2 * ε ^ 2 + ((n : ℝ) - s) / 2 * t * r ^ 2|
        ≤ (1 - t) ^ (-s / 2) * t ^ (((n : ℝ) + s) / 2 - 1) * (ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) *
          (((n : ℝ) + s) * (ε ^ 2 + t * r ^ 2)) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = ((n : ℝ) + s) * (1 - t) ^ (-s / 2) * t ^ (((n : ℝ) + s) / 2 - 1) *
          ((ε ^ 2 + t * r ^ 2) ^ (-s / 2 - 1) * (ε ^ 2 + t * r ^ 2)) := by ring
      _ ≤ ((n : ℝ) + s) * (1 - t) ^ (-s / 2) * t ^ (((n : ℝ) + s) / 2 - 1) * ε ^ (-s) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ ((n : ℝ) + s) * (1 - t) ^ (-s / 2) * t ^ ((n : ℝ) / 2 - 1) * ε ^ (-s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le (by positivity)) (by positivity)
      _ = ((n : ℝ) + s) * ε ^ (-s) * (t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2)) := by ring
  have hUV'_int : IntegrableOn (fun t : ℝ => U t * V' t) (Ioo 0 1) :=
    IntegrableOn.congr_fun (hK_int.const_mul (2 / s)) (fun t ht => (hUV'_eq ht).symm) measurableSet_Ioo
  have hU'V_int : IntegrableOn (fun t : ℝ => U' t * V t) (Ioo 0 1) := by
    -- Bound |V t| ≤ C * (1 - t) on Ioo 0 1 using MVT on [1/2, 1] and boundedness on (0, 1/2]
    have hV1 : V 1 = 0 := by dsimp only [V]; simp
    have hV'_cont : ContinuousOn V' (Icc (1 / 2 : ℝ) 1) := by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hbase : 0 < ε ^ 2 + t * r ^ 2 := by positivity
      dsimp only [V']
      have h1 : ContinuousAt (fun z : ℝ => z ^ ((n : ℝ) / 2 - 1)) t :=
        continuousAt_id.rpow_const (Or.inl ht0.ne')
      have h2 : ContinuousAt (fun z : ℝ => (ε ^ 2 + z * r ^ 2) ^ (-s / 2 - 1)) t :=
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).rpow_const (Or.inl hbase.ne')
      have h3 : ContinuousAt (fun z : ℝ => (n : ℝ) / 2 * ε ^ 2 + ((n : ℝ) - s) / 2 * z * r ^ 2) t :=
        continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)
      exact ((h1.mul h2).mul h3).continuousWithinAt
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV'_cont
    set M' : ℝ := max (|M| + 1) (4 * ε ^ (-s))
    have hM' : 0 < M' := lt_of_lt_of_le (by positivity : 0 < 4 * ε ^ (-s)) (le_max_right _ _)
    have hV_le : ∀ t ∈ Ioo (0 : ℝ) 1, |V t| ≤ M' * (1 - t) := by
      intro t ht
      by_cases ht12 : (1 / 2 : ℝ) ≤ t
      · have hdiff : DifferentiableOn ℝ V (Ioo t 1) := fun z hz =>
          (hV_deriv z (by linarith [hz.1])).differentiableAt.differentiableWithinAt
        have hcont : ContinuousOn V (Icc t 1) := fun z hz =>
          (hV_deriv z (by linarith [hz.1])).continuousAt.continuousWithinAt
        obtain ⟨c, hc, hMVT⟩ := exists_deriv_eq_slope V ht.2 hcont hdiff
        have hVc : deriv V c = V' c := (hV_deriv c (by linarith [hc.1])).deriv
        rw [hVc, hV1, zero_sub] at hMVT
        have hVt : V t = -V' c * (1 - t) := by
          have hne : 1 - t ≠ 0 := by linarith [ht.2]
          have := (eq_div_iff hne).mp hMVT
          linarith
        rw [hVt, abs_mul, abs_neg, abs_of_pos (show 0 < 1 - t by linarith [ht.2])]
        have hcM : |V' c| ≤ M := by
          have := hM c ⟨by linarith [hc.1], hc.2.le⟩
          rwa [Real.norm_eq_abs] at this
        have hle : M ≤ M' := le_trans (le_trans (le_abs_self M) (by linarith)) (le_max_left _ _)
        exact mul_le_mul_of_nonneg_right (hcM.trans hle) (show 0 ≤ 1 - t by linarith [ht.2])
      · push Not at ht12
        have h1 : |V t| ≤ 2 * ε ^ (-s) := by
          dsimp only [V]
          have hbase_nn : 0 ≤ ε ^ 2 + t * r ^ 2 := by nlinarith [ht.1, sq_nonneg ε, sq_nonneg r]
          have ha : t ^ ((n : ℝ) / 2) * (ε ^ 2 + t * r ^ 2) ^ (-s / 2) ≤ ε ^ (-s) := by
            have ht1 : t ^ ((n : ℝ) / 2) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by positivity)
            have he1 : (ε ^ 2 + t * r ^ 2) ^ (-s / 2) ≤ ε ^ (-s) := by
              calc
                (ε ^ 2 + t * r ^ 2) ^ (-s / 2) ≤ (ε ^ 2) ^ (-s / 2) :=
                  Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) (by nlinarith [ht.1, sq_nonneg r]) (by linarith)
                _ = ε ^ (-s) := by
                  rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; congr 1; push_cast; ring
            calc
              _ ≤ 1 * ε ^ (-s) := mul_le_mul ht1 he1 (Real.rpow_nonneg hbase_nn _) zero_le_one
              _ = ε ^ (-s) := one_mul _
          have hb : (ε ^ 2 + r ^ 2) ^ (-s / 2) ≤ ε ^ (-s) := by
            calc
              (ε ^ 2 + r ^ 2) ^ (-s / 2) ≤ (ε ^ 2) ^ (-s / 2) :=
                Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) (by nlinarith [sq_nonneg r]) (by linarith)
              _ = ε ^ (-s) := by
                rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; congr 1; push_cast; ring
          have hnn1 : 0 ≤ t ^ ((n : ℝ) / 2) * (ε ^ 2 + t * r ^ 2) ^ (-s / 2) :=
            mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg hbase_nn _)
          have hnn2 : 0 ≤ (ε ^ 2 + r ^ 2) ^ (-s / 2) :=
            Real.rpow_nonneg (by positivity) _
          rw [abs_le]
          constructor <;> linarith
        have hle : 4 * ε ^ (-s) ≤ M' := le_max_right _ _
        nlinarith [Real.rpow_pos_of_pos hε (-s)]
    have hbeta : IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * (1 - t) ^ (-s / 2)) (Ioo 0 1) := by
      simpa [show (1 - s / 2) - 1 = -s / 2 by ring] using
        integrableOn_Ioo_beta (u := s / 2) (v := 1 - s / 2) (by linarith) (by linarith)
    refine (hbeta.const_mul M').mono'
      (by dsimp only [U', V]; fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    have hU'pos : 0 < U' t := mul_pos (Real.rpow_pos_of_pos ht.1 _)
      (Real.rpow_pos_of_pos (by linarith [ht.2]) _)
    rw [abs_of_pos hU'pos]
    have hpow : (1 - t) ^ (-1 - s / 2) * (1 - t) = (1 - t) ^ (-s / 2) := by
      conv_lhs => rhs; rw [← Real.rpow_one (1 - t)]
      rw [← Real.rpow_add (by linarith [ht.2])]; congr 1; ring
    calc
      U' t * |V t| ≤ U' t * (M' * (1 - t)) := mul_le_mul_of_nonneg_left (hV_le t ht) hU'pos.le
      _ = M' * (t ^ (s / 2 - 1) * ((1 - t) ^ (-1 - s / 2) * (1 - t))) := by dsimp only [U']; ring
      _ = M' * (t ^ (s / 2 - 1) * (1 - t) ^ (-s / 2)) := by rw [hpow]
  -- Apply FTC on [δ, 1 - δ] and let δ → 0+
  have hIBP : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      (∫ t in Ioo δ (1 - δ), (U' t * V t + U t * V' t)) =
        U (1 - δ) * V (1 - δ) - U δ * V δ := by
    intro δ hδ0 hδ12
    have hle : δ ≤ 1 - δ := by linarith
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
    have hder : ∀ t ∈ uIcc δ (1 - δ), HasDerivAt (fun z => U z * V z) (U' t * V t + U t * V' t) t := by
      intro t ht
      rw [uIcc_of_le hle] at ht
      have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hU_deriv t ht_oo).mul (hV_deriv t ht_oo.1)
    have hint_iv : IntervalIntegrable (fun t => U' t * V t + U t * V' t) volume δ (1 - δ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
      exact (hU'V_int.add hUV'_int).mono_set fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_iv
  -- Limit of integral on Ioo δ (1 - δ) as δ → 0+
  have hlim_int : Tendsto (fun δ : ℝ => ∫ t in Ioo δ (1 - δ), (U' t * V t + U t * V' t))
      (𝓝[>] 0) (𝓝 (∫ t in Ioo (0 : ℝ) 1, (U' t * V t + U t * V' t))) := by
    have hsum_int : IntegrableOn (fun t => U' t * V t + U t * V' t) (Ioo 0 1) :=
      hU'V_int.add hUV'_int
    have heq : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        (∫ t in Ioo δ (1 - δ), (U' t * V t + U t * V' t)) =
        ∫ t in Ioo (0 : ℝ) 1, (Ioo δ (1 - δ)).indicator (fun t => U' t * V t + U t * V' t) t := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      have hsub_oo : Ioo δ (1 - δ) ⊆ Ioo (0 : ℝ) 1 :=
        fun t ht => ⟨by linarith [ht.1, hδ.1], by linarith [ht.2, hδ.1]⟩
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub_oo]
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t => ‖U' t * V t + U t * V' t‖) ?_ ?_ hsum_int.norm ?_
    · filter_upwards with δ
      exact hsum_int.aestronglyMeasurable.indicator measurableSet_Ioo
    · filter_upwards with δ
      filter_upwards with t
      exact norm_indicator_le_norm_self _ _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
          (Ioo δ (1 - δ)).indicator (fun z => U' z * V z + U z * V' z) t =
          U' t * V t + U t * V' t := by
        filter_upwards [Ioo_mem_nhdsGT (lt_min ht.1 (show 0 < 1 - t by linarith [ht.2]))] with δ hδ
        rw [indicator_of_mem]
        exact ⟨lt_of_lt_of_le hδ.2 (min_le_left _ _), by
          have := lt_of_lt_of_le hδ.2 (min_le_right _ _); linarith⟩
      exact tendsto_const_nhds.congr' (EventuallyEq.symm hev)
  -- Boundary terms tend to 0 as δ → 0+
  have hbd_lo : Tendsto (fun δ : ℝ => U δ * V δ) (𝓝[>] 0) (𝓝 0) := by
    have hU0 : Tendsto U (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun δ : ℝ => δ / (1 - δ)) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun δ : ℝ => δ / (1 - δ)) 0 :=
          continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun δ : ℝ => (δ / (1 - δ)) ^ (s / 2)) (𝓝[>] 0) (𝓝 (0 ^ (s / 2))) :=
        (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ s / 2)).continuousAt.tendsto.comp h1
      rw [Real.zero_rpow (by linarith)] at h2
      simpa [U] using h2.const_mul (2 / s)
    have hV_bd : ∀ᶠ δ : ℝ in 𝓝[>] 0, ‖U δ * V δ‖ ≤ (2 * ε ^ (-s)) * ‖U δ‖ := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      rw [norm_mul, mul_comm (2 * ε ^ (-s))]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      dsimp only [V]
      have hbase_nn : 0 ≤ ε ^ 2 + δ * r ^ 2 := by nlinarith [hδ.1, sq_nonneg ε, sq_nonneg r]
      have ha : δ ^ ((n : ℝ) / 2) * (ε ^ 2 + δ * r ^ 2) ^ (-s / 2) ≤ ε ^ (-s) := by
        have ht1 : δ ^ ((n : ℝ) / 2) ≤ 1 := Real.rpow_le_one hδ.1.le (by linarith [hδ.2]) (by positivity)
        have he1 : (ε ^ 2 + δ * r ^ 2) ^ (-s / 2) ≤ ε ^ (-s) := by
          calc
            (ε ^ 2 + δ * r ^ 2) ^ (-s / 2) ≤ (ε ^ 2) ^ (-s / 2) :=
              Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) (by nlinarith [hδ.1, sq_nonneg r]) (by linarith)
            _ = ε ^ (-s) := by
              rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; congr 1; push_cast; ring
        calc
          _ ≤ 1 * ε ^ (-s) := mul_le_mul ht1 he1 (Real.rpow_nonneg hbase_nn _) zero_le_one
          _ = ε ^ (-s) := one_mul _
      have hb : (ε ^ 2 + r ^ 2) ^ (-s / 2) ≤ ε ^ (-s) := by
        calc
          (ε ^ 2 + r ^ 2) ^ (-s / 2) ≤ (ε ^ 2) ^ (-s / 2) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) (by nlinarith [sq_nonneg r]) (by linarith)
          _ = ε ^ (-s) := by
            rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; congr 1; push_cast; ring
      have hnn1 : 0 ≤ δ ^ ((n : ℝ) / 2) * (ε ^ 2 + δ * r ^ 2) ^ (-s / 2) :=
        mul_nonneg (Real.rpow_nonneg hδ.1.le _) (Real.rpow_nonneg hbase_nn _)
      have hnn2 : 0 ≤ (ε ^ 2 + r ^ 2) ^ (-s / 2) :=
        Real.rpow_nonneg (by positivity) _
      rw [abs_le]
      constructor <;> linarith
    exact squeeze_zero_norm' hV_bd (by simpa using hU0.norm.const_mul (2 * ε ^ (-s)))
  have hbd_hi : Tendsto (fun δ : ℝ => U (1 - δ) * V (1 - δ)) (𝓝[>] 0) (𝓝 0) := by
    have hslope : Tendsto (fun δ : ℝ => (V (1 - δ) - V 1) / (-δ)) (𝓝[>] 0) (𝓝 (V' 1)) := by
      have hd := (hV_deriv 1 zero_lt_one).tendsto_slope_zero
      have hneg : Tendsto (fun δ : ℝ => -δ) (𝓝[>] 0) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((continuous_neg (G := ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with δ hδ; exact neg_ne_zero.mpr (ne_of_gt hδ)⟩
      have hcomp := hd.comp hneg
      simpa [Function.comp_def, smul_eq_mul, div_eq_inv_mul, sub_eq_add_neg] using hcomp
    have hV1 : V 1 = 0 := by dsimp only [V]; simp
    have hpref : Tendsto (fun δ : ℝ => -(2 / s) * (1 - δ) ^ (s / 2) * δ ^ (1 - s / 2))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun δ : ℝ => (1 - δ) ^ (s / 2)) (𝓝[>] 0) (𝓝 ((1 - 0) ^ (s / 2))) :=
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))).tendsto.mono_left
          nhdsWithin_le_nhds
      have h2 : Tendsto (fun δ : ℝ => δ ^ (1 - s / 2)) (𝓝[>] 0) (𝓝 (0 ^ (1 - s / 2))) :=
        (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 1 - s / 2)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      rw [Real.zero_rpow (by linarith)] at h2
      simpa using ((h1.const_mul (-(2 / s))).mul h2)
    have hprod := hpref.mul hslope
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
    have h1δ : 0 < 1 - δ := by linarith [hδ.2]
    dsimp only [U]
    rw [show 1 - (1 - δ) = δ by ring, Real.div_rpow h1δ.le hδ.1.le, hV1, sub_zero]
    have hδ_pow : δ ^ (1 - s / 2) / (-δ) = -(δ ^ (s / 2))⁻¹ := by
      have hne : δ ≠ 0 := hδ.1.ne'
      have h1 : δ ^ (1 - s / 2) = δ * (δ ^ (s / 2))⁻¹ := by
        rw [← Real.rpow_neg hδ.1.le]
        conv_rhs => lhs; rw [← Real.rpow_one δ]
        rw [← Real.rpow_add hδ.1, sub_eq_add_neg]
      rw [h1]
      field_simp [hne]
    calc
      -(2 / s) * (1 - δ) ^ (s / 2) * δ ^ (1 - s / 2) * (V (1 - δ) / -δ)
        = -(2 / s) * (1 - δ) ^ (s / 2) * (δ ^ (1 - s / 2) / -δ) * V (1 - δ) := by ring
      _ = 2 / s * ((1 - δ) ^ (s / 2) / δ ^ (s / 2)) * V (1 - δ) := by
          rw [hδ_pow, div_eq_mul_inv]; ring
  have hlim_rhs : Tendsto (fun δ : ℝ => U (1 - δ) * V (1 - δ) - U δ * V δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using hbd_hi.sub hbd_lo
  have hlim_eq : Tendsto (fun δ : ℝ => ∫ t in Ioo δ (1 - δ), (U' t * V t + U t * V' t))
      (𝓝[>] 0) (𝓝 0) := by
    refine hlim_rhs.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
    exact (hIBP δ hδ.1 hδ.2).symm
  have hzero : (∫ t in Ioo (0 : ℝ) 1, (U' t * V t + U t * V' t)) = 0 :=
    tendsto_nhds_unique hlim_int hlim_eq
  rw [integral_add hU'V_int hUV'_int] at hzero
  have hUV'_val : (∫ t in Ioo (0 : ℝ) 1, U t * V' t) =
      (2 / s) * ∫ t in Ioo (0 : ℝ) 1, K_integrand n s ε r t := by
    rw [setIntegral_congr_fun measurableSet_Ioo hUV'_eq, integral_const_mul]
  linarith

-- Step 4c helper: joint integrability of F(v, τ) on Ioi 0 × Ioi 0
lemma integrable_F_prod {n : ℕ} {s ε : ℝ} (hn : 1 ≤ n) (hs0 : 0 < s) (hs2 : s < 2)
    (hε : 0 < ε) (x : Space n) :
    Integrable (Function.uncurry fun v τ : ℝ =>
        v ^ (s / 2 - 1) * τ⁻¹ *
          ((1 + τ) ^ (-(n : ℝ) / 2) * Real.exp (-v * τ * (ε ^ 2 + ‖x‖ ^ 2 / (1 + τ))) -
            Real.exp (-v * τ * (ε ^ 2 + ‖x‖ ^ 2))))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let F : ℝ → ℝ → ℝ := fun v τ =>
    v ^ (s / 2 - 1) * τ⁻¹ *
      ((1 + τ) ^ (-(n : ℝ) / 2) * Real.exp (-v * τ * (ε ^ 2 + ‖x‖ ^ 2 / (1 + τ))) -
        Real.exp (-v * τ * (ε ^ 2 + ‖x‖ ^ 2)))
  change Integrable (Function.uncurry F)
    ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))
  rw [integrable_prod_iff']
  · constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτ0 : 0 < τ := hτ
      have hA : 0 < τ * (ε ^ 2 + ‖x‖ ^ 2 / (1 + τ)) := by positivity
      have hB : 0 < τ * (ε ^ 2 + ‖x‖ ^ 2) := by positivity
      have h1 := integrableOn_Ioi_rpow_mul_exp hA (show 0 < s / 2 by linarith)
      have h2 := integrableOn_Ioi_rpow_mul_exp hB (show 0 < s / 2 by linarith)
      have heq : (fun v : ℝ => Function.uncurry F (v, τ)) =
          (fun v : ℝ => (τ⁻¹ * (1 + τ) ^ (-(n : ℝ) / 2)) *
              (v ^ (s / 2 - 1) * Real.exp (-(τ * (ε ^ 2 + ‖x‖ ^ 2 / (1 + τ))) * v)) -
            τ⁻¹ * (v ^ (s / 2 - 1) * Real.exp (-(τ * (ε ^ 2 + ‖x‖ ^ 2)) * v))) := by
        funext v; dsimp only [Function.uncurry, F]; ring_nf
      rw [heq]
      exact (h1.const_mul _).sub (h2.const_mul _)
    · have hbound_int : IntegrableOn
          (fun τ : ℝ => Real.Gamma (s / 2) * ε ^ (-s) *
            (((n : ℝ) + 1) * min (τ ^ (-s / 2)) (τ ^ (-1 - s / 2)))) (Ioi 0) := by
        have hlo : IntegrableOn (fun τ : ℝ => τ ^ (-s / 2)) (Ioo 0 1) := by
          have hb := integrableOn_Ioo_beta (u := 1 - s / 2) (v := 1) (by linarith) zero_lt_one
          exact hb.congr_fun (fun τ _ => by simp [show (1 - s / 2) - 1 = -s / 2 by ring]) measurableSet_Ioo
        have hhi : IntegrableOn (fun τ : ℝ => τ ^ (-1 - s / 2)) (Ioi 1) :=
          integrableOn_Ioi_rpow_of_lt (a := -1 - s / 2) (c := 1) (by linarith) zero_lt_one
        have hmin : IntegrableOn (fun τ : ℝ => min (τ ^ (-s / 2)) (τ ^ (-1 - s / 2))) (Ioi 0) := by
          rw [show Ioi (0 : ℝ) = (Ioo 0 1 ∪ {1}) ∪ Ioi 1 by
            ext z; simp only [mem_Ioi, mem_union, mem_Ioo, mem_singleton_iff]
            constructor
            · intro hz
              rcases lt_trichotomy z 1 with h1 | rfl | h1
              · exact Or.inl (Or.inl ⟨hz, h1⟩)
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr h1
            · rintro ((⟨hz, _⟩ | rfl) | hz)
              · exact hz
              · norm_num
              · linarith]
          refine IntegrableOn.union (IntegrableOn.union ?_ (integrableOn_singleton (hx := by simp))) ?_
          · refine hlo.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
            rw [Real.norm_of_nonneg (le_min (Real.rpow_nonneg hτ.1.le _) (Real.rpow_nonneg hτ.1.le _))]
            exact min_le_left _ _
          · refine hhi.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
            have hτ0 : 0 ≤ τ := by linarith [hτ.out]
            rw [Real.norm_of_nonneg (le_min (Real.rpow_nonneg hτ0 _) (Real.rpow_nonneg hτ0 _))]
            exact min_le_right _ _
        exact (hmin.const_mul ((n : ℝ) + 1)).const_mul (Real.Gamma (s / 2) * ε ^ (-s))
      refine hbound_int.mono' (AEStronglyMeasurable.integral_prod_right'
        (f := Function.uncurry fun τ v => ‖F v τ‖) (by
          have hmeas : Measurable (Function.uncurry fun τ v => ‖F v τ‖) := by
            unfold Function.uncurry F; fun_prop
          exact hmeas.aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτ0 : 0 < τ := hτ
      have h1τ : 0 < 1 + τ := by linarith
      set A : ℝ := ε ^ 2 + ‖x‖ ^ 2 / (1 + τ)
      set B : ℝ := ε ^ 2 + ‖x‖ ^ 2
      have hA0 : 0 < A := by dsimp only [A]; positivity
      have hB0 : 0 < B := by dsimp only [B]; positivity
      have hAB : A ≤ B := by
        dsimp only [A, B]
        have : ‖x‖ ^ 2 / (1 + τ) ≤ ‖x‖ ^ 2 := div_le_self (sq_nonneg _) (by linarith)
        linarith
      have hA_ge : ε ^ 2 ≤ A := by dsimp only [A]; linarith [div_nonneg (sq_nonneg ‖x‖) h1τ.le]
      have hA_pow : A ^ (-s / 2) ≤ ε ^ (-s) := by
        calc
          A ^ (-s / 2) ≤ (ε ^ 2) ^ (-s / 2) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) hA_ge (by linarith)
          _ = ε ^ (-s) := by
            rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; congr 1; push_cast; ring
      dsimp only [Function.uncurry]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hpt : ∀ v ∈ Ioi (0 : ℝ), ‖F v τ‖ ≤
          τ⁻¹ * (1 - (1 + τ) ^ (-(n : ℝ) / 2)) * (v ^ (s / 2 - 1) * Real.exp (-(τ * A) * v)) +
          τ⁻¹ * (v ^ (s / 2 - 1) * Real.exp (-(τ * A) * v) - v ^ (s / 2 - 1) * Real.exp (-(τ * B) * v)) := by
        intro v hv
        have hv0 : 0 < v := hv
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hv0 _) (inv_pos.mpr hτ0))]
        have hsplit : (1 + τ) ^ (-(n : ℝ) / 2) * Real.exp (-v * τ * A) - Real.exp (-v * τ * B) =
            ((1 + τ) ^ (-(n : ℝ) / 2) - 1) * Real.exp (-v * τ * A) +
              (Real.exp (-v * τ * A) - Real.exp (-v * τ * B)) := by ring
        have hn_nonpos : -(n : ℝ) / 2 ≤ 0 := by
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        have h1le : (1 + τ) ^ (-(n : ℝ) / 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hn_nonpos
        have hege : Real.exp (-v * τ * B) ≤ Real.exp (-v * τ * A) := by
          apply Real.exp_le_exp.mpr
          have hvt : 0 < v * τ := mul_pos hv0 hτ0
          nlinarith
        have habs : |(1 + τ) ^ (-(n : ℝ) / 2) * Real.exp (-v * τ * A) - Real.exp (-v * τ * B)| ≤
            (1 - (1 + τ) ^ (-(n : ℝ) / 2)) * Real.exp (-v * τ * A) +
              (Real.exp (-v * τ * A) - Real.exp (-v * τ * B)) := by
          rw [hsplit]
          calc
            _ ≤ |((1 + τ) ^ (-(n : ℝ) / 2) - 1) * Real.exp (-v * τ * A)| +
                  |Real.exp (-v * τ * A) - Real.exp (-v * τ * B)| := abs_add_le _ _
            _ = (1 - (1 + τ) ^ (-(n : ℝ) / 2)) * Real.exp (-v * τ * A) +
                  (Real.exp (-v * τ * A) - Real.exp (-v * τ * B)) := by
              rw [abs_mul, abs_of_nonpos (by linarith), abs_of_pos (Real.exp_pos _),
                abs_of_nonneg (by linarith)]; ring
        calc
          v ^ (s / 2 - 1) * τ⁻¹ *
              |(1 + τ) ^ (-(n : ℝ) / 2) * Real.exp (-v * τ * A) - Real.exp (-v * τ * B)|
            ≤ v ^ (s / 2 - 1) * τ⁻¹ * ((1 - (1 + τ) ^ (-(n : ℝ) / 2)) * Real.exp (-v * τ * A) +
                (Real.exp (-v * τ * A) - Real.exp (-v * τ * B))) :=
              mul_le_mul_of_nonneg_left habs (by positivity)
          _ = _ := by ring_nf
      have hintA := integrableOn_Ioi_rpow_mul_exp (mul_pos hτ0 hA0) (show 0 < s / 2 by linarith)
      have hintB := integrableOn_Ioi_rpow_mul_exp (mul_pos hτ0 hB0) (show 0 < s / 2 by linarith)
      have hintF : IntegrableOn (fun v => ‖F v τ‖) (Ioi 0) := by
        have heq : EqOn
            (fun v : ℝ => (τ⁻¹ * (1 + τ) ^ (-(n : ℝ) / 2)) *
                (v ^ (s / 2 - 1) * Real.exp (-(τ * A) * v)) -
              τ⁻¹ * (v ^ (s / 2 - 1) * Real.exp (-(τ * B) * v)))
            (fun v : ℝ => F v τ) (Ioi 0) := by
          intro v _; dsimp only [F, A, B]; ring_nf
        exact (IntegrableOn.congr_fun ((hintA.const_mul _).sub (hintB.const_mul _)) heq measurableSet_Ioi).norm
      have hint_p1 : IntegrableOn
          (fun v : ℝ => τ⁻¹ * (1 - (1 + τ) ^ (-(n : ℝ) / 2)) * (v ^ (s / 2 - 1) * Real.exp (-(τ * A) * v)))
          (Ioi 0) := hintA.const_mul _
      have hint_p2 : IntegrableOn
          (fun v : ℝ => τ⁻¹ * (v ^ (s / 2 - 1) * Real.exp (-(τ * A) * v) - v ^ (s / 2 - 1) * Real.exp (-(τ * B) * v)))
          (Ioi 0) := (hintA.sub hintB).const_mul _
      have hle_int : (∫ v in Ioi (0 : ℝ), ‖F v τ‖) ≤
          ∫ v in Ioi (0 : ℝ),
            (τ⁻¹ * (1 - (1 + τ) ^ (-(n : ℝ) / 2)) * (v ^ (s / 2 - 1) * Real.exp (-(τ * A) * v)) +
              τ⁻¹ * (v ^ (s / 2 - 1) * Real.exp (-(τ * A) * v) - v ^ (s / 2 - 1) * Real.exp (-(τ * B) * v))) :=
        setIntegral_mono_on hintF (hint_p1.add hint_p2) measurableSet_Ioi hpt
      rw [integral_add hint_p1 hint_p2,
        integral_const_mul, integral_const_mul, integral_sub hintA hintB,
        integral_Ioi_rpow_mul_exp (mul_pos hτ0 hA0) (show 0 < s / 2 by linarith),
        integral_Ioi_rpow_mul_exp (mul_pos hτ0 hB0) (show 0 < s / 2 by linarith)] at hle_int
      have hτA : (τ * A) ^ (-(s / 2)) = τ ^ (-s / 2) * A ^ (-s / 2) := by
        rw [Real.mul_rpow hτ0.le hA0.le, neg_div]
      have hτB : (τ * B) ^ (-(s / 2)) = τ ^ (-s / 2) * B ^ (-s / 2) := by
        rw [Real.mul_rpow hτ0.le hB0.le, neg_div]
      rw [hτA, hτB] at hle_int
      have hτ_pow : τ⁻¹ * τ ^ (-s / 2) = τ ^ (-1 - s / 2) := by
        rw [← Real.rpow_neg_one τ, ← Real.rpow_add hτ0]; congr 1; ring
      have h1_bound : 1 - (1 + τ) ^ (-(n : ℝ) / 2) ≤ min 1 (((n : ℝ) / 2) * τ) := by
        refine le_min ?_ ?_
        · linarith [Real.rpow_nonneg h1τ.le (-(n : ℝ) / 2)]
        · have h1 : (1 + τ) ^ (-(n : ℝ) / 2) = Real.exp ((-(n : ℝ) / 2) * Real.log (1 + τ)) := by
            rw [Real.rpow_def_of_pos h1τ]; ring_nf
          have h2 : 1 - Real.exp ((-(n : ℝ) / 2) * Real.log (1 + τ)) ≤ ((n : ℝ) / 2) * Real.log (1 + τ) := by
            linarith [Real.add_one_le_exp ((-(n : ℝ) / 2) * Real.log (1 + τ))]
          have h3 : Real.log (1 + τ) ≤ τ := by
            linarith [Real.log_le_sub_one_of_pos h1τ]
          rw [h1]
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have h2_bound : A ^ (-s / 2) - B ^ (-s / 2) ≤ ε ^ (-s) * min 1 τ := by
        rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg hε.le (-s)), mul_one]
        refine le_min ?_ ?_
        · have hBnn : 0 ≤ B ^ (-s / 2) := Real.rpow_nonneg hB0.le _
          linarith [hA_pow]
        · have hq0 : 0 < A / B := div_pos hA0 hB0
          have hq1 : A / B ≤ 1 := (div_le_one hB0).mpr hAB
          have hpow_ge : A / B ≤ (A / B) ^ (s / 2) := by
            simpa [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith : s / 2 ≤ 1)
          have hfac : A ^ (-s / 2) - B ^ (-s / 2) = A ^ (-s / 2) * (1 - (A / B) ^ (s / 2)) := by
            rw [Real.div_rpow hA0.le hB0.le, mul_sub, mul_one, mul_div_assoc',
              ← Real.rpow_add hA0, show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero,
              one_div, ← Real.rpow_neg hB0.le, neg_div]
          have h1sub : 1 - A / B ≤ τ := by
            rw [show 1 - A / B = (B - A) / B by field_simp [hB0.ne']]
            have hBA : B - A = ‖x‖ ^ 2 * τ / (1 + τ) := by
              dsimp only [A, B]
              field_simp [h1τ.ne']; ring
            rw [hBA]
            have h1 : ‖x‖ ^ 2 / (1 + τ) ≤ B := by
              dsimp only [B]
              have : ‖x‖ ^ 2 / (1 + τ) ≤ ‖x‖ ^ 2 := div_le_self (sq_nonneg _) (by linarith)
              linarith [sq_nonneg ε]
            calc
              ‖x‖ ^ 2 * τ / (1 + τ) / B = (‖x‖ ^ 2 / (1 + τ)) / B * τ := by ring
              _ ≤ 1 * τ := mul_le_mul_of_nonneg_right ((div_le_one hB0).mpr h1) hτ0.le
              _ = τ := one_mul τ
          have hpow_le1 : (A / B) ^ (s / 2) ≤ 1 := Real.rpow_le_one hq0.le hq1 (by linarith)
          rw [hfac]
          exact mul_le_mul hA_pow (by linarith) (by linarith) (by positivity)
      have hmin_mul : τ ^ (-1 - s / 2) * min 1 τ = min (τ ^ (-s / 2)) (τ ^ (-1 - s / 2)) := by
        rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg hτ0.le _), mul_one, min_comm]
        congr 1
        conv_lhs => rhs; rw [← Real.rpow_one τ]
        rw [← Real.rpow_add hτ0]; congr 1; ring
      have hmin_n : min 1 (((n : ℝ) / 2) * τ) ≤ (n : ℝ) * min 1 τ := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        by_cases h1 : 1 ≤ τ
        · rw [min_eq_left h1]
          exact le_trans (min_le_left _ _) (by nlinarith)
        · push Not at h1
          rw [min_eq_right h1.le]
          exact le_trans (min_le_right _ _) (by nlinarith)
      have hGpos : 0 ≤ Real.Gamma (s / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
      have hsimp_rhs :
          τ⁻¹ * (1 - (1 + τ) ^ (-(n : ℝ) / 2)) * (Real.Gamma (s / 2) * (τ ^ (-s / 2) * A ^ (-s / 2))) +
          τ⁻¹ * (Real.Gamma (s / 2) * (τ ^ (-s / 2) * A ^ (-s / 2)) -
            Real.Gamma (s / 2) * (τ ^ (-s / 2) * B ^ (-s / 2))) =
          Real.Gamma (s / 2) * τ ^ (-1 - s / 2) *
            ((1 - (1 + τ) ^ (-(n : ℝ) / 2)) * A ^ (-s / 2) + (A ^ (-s / 2) - B ^ (-s / 2))) := by
        rw [← hτ_pow]; ring
      rw [hsimp_rhs] at hle_int
      have hcomb : (1 - (1 + τ) ^ (-(n : ℝ) / 2)) * A ^ (-s / 2) + (A ^ (-s / 2) - B ^ (-s / 2)) ≤
          ε ^ (-s) * (((n : ℝ) + 1) * min 1 τ) := by
        have hp1 : (1 - (1 + τ) ^ (-(n : ℝ) / 2)) * A ^ (-s / 2) ≤
            ((n : ℝ) * min 1 τ) * ε ^ (-s) :=
          mul_le_mul (h1_bound.trans hmin_n) hA_pow (by positivity) (by positivity)
        linarith [h2_bound]
      calc
        (∫ v in Ioi (0 : ℝ), ‖F v τ‖)
          ≤ Real.Gamma (s / 2) * τ ^ (-1 - s / 2) *
              (ε ^ (-s) * (((n : ℝ) + 1) * min 1 τ)) :=
            hle_int.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))
        _ = Real.Gamma (s / 2) * ε ^ (-s) * (((n : ℝ) + 1) * (τ ^ (-1 - s / 2) * min 1 τ)) := by ring
        _ = Real.Gamma (s / 2) * ε ^ (-s) *
              (((n : ℝ) + 1) * min (τ ^ (-s / 2)) (τ ^ (-1 - s / 2))) := by rw [hmin_mul]
  · have hmeas : Measurable (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
    exact hmeas.aestronglyMeasurable

-- Main theorem of Section 4: fractionalLaplacian n s (L_eps ε) x = K_kernel n s ε x
lemma fracLap_L_eps_eq_K {n : ℕ} {s ε : ℝ} (hn : 1 ≤ n) (hs0 : 0 < s) (hs2 : s < 2)
    (hε : 0 < ε) (x : Space n) :
    OMA.S_mo_397681.fractionalLaplacian n s (L_eps ε) x = K_kernel n s ε x := by
  have : Nontrivial (Space n) := nontrivial_space hn
  have hns_pos : 0 < ((n : ℝ) + s) / 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hGns : Real.Gamma (((n : ℝ) + s) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hns_pos).ne'
  set Δ : Space n → ℝ := fun y => L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2
  -- Step 4a: Replace ‖y‖^(-(n+s)) by Gamma integral and swap (y, v)
  have hstep1 : (∫ y : Space n, Δ y / ‖y‖ ^ ((n : ℝ) + s)) =
      (Real.Gamma (((n : ℝ) + s) / 2))⁻¹ *
        ∫ v in Ioi (0 : ℝ), v ^ (((n : ℝ) + s) / 2 - 1) *
          ∫ y : Space n, Δ y * Real.exp (-v * ‖y‖ ^ 2) := by
    have hae : (fun y : Space n => Δ y / ‖y‖ ^ ((n : ℝ) + s)) =ᵐ[volume]
        (fun y : Space n => (Real.Gamma (((n : ℝ) + s) / 2))⁻¹ *
          ∫ v in Ioi (0 : ℝ), Δ y * (v ^ (((n : ℝ) + s) / 2 - 1) * Real.exp (-v * ‖y‖ ^ 2))) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Space n))] with y hy
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hgam := inv_rpow_eq_gamma_integral (r := ‖y‖ ^ 2) (p := ((n : ℝ) + s) / 2)
        (sq_pos_of_pos hyn) hns_pos
      have hpow : (‖y‖ ^ 2) ^ (-(((n : ℝ) + s) / 2)) = (‖y‖ ^ ((n : ℝ) + s))⁻¹ := by
        rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hyn.le, ← Real.rpow_neg hyn.le]
        congr 1; push_cast; ring
      rw [hpow] at hgam
      rw [div_eq_mul_inv, hgam, integral_const_mul]
      have heq : (fun v : ℝ => v ^ (((n : ℝ) + s) / 2 - 1) * Real.exp (-‖y‖ ^ 2 * v)) =
          (fun v : ℝ => v ^ (((n : ℝ) + s) / 2 - 1) * Real.exp (-v * ‖y‖ ^ 2)) := by
        funext v; ring_nf
      rw [heq]
      ring
    rw [integral_congr_ae hae, integral_const_mul]
    congr 1
    let G1 : Space n → ℝ → ℝ := fun y v => Δ y * (v ^ (((n : ℝ) + s) / 2 - 1) * Real.exp (-v * ‖y‖ ^ 2))
    have hG1_prod : Integrable (Function.uncurry G1) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [integrable_prod_iff]
      · constructor
        · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Space n))] with y hy
          have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
          have hint := integrableOn_Ioi_rpow_mul_exp (sq_pos_of_pos hyn) hns_pos
          have heq : (fun v : ℝ => Function.uncurry G1 (y, v)) =
              (fun v : ℝ => Δ y * (v ^ (((n : ℝ) + s) / 2 - 1) * Real.exp (-‖y‖ ^ 2 * v))) := by
            funext v; dsimp only [Function.uncurry, G1]; ring_nf
          rw [heq]
          exact hint.const_mul (Δ y)
        · have hΔ := (integrable_L_eps_second_diff hn hs0 hs2 hε x).norm
          refine (hΔ.const_mul (Real.Gamma (((n : ℝ) + s) / 2))).congr ?_
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Space n))] with y hy
          have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
          have hgam := integral_Ioi_rpow_mul_exp (a := ‖y‖ ^ 2) (p := ((n : ℝ) + s) / 2)
            (sq_pos_of_pos hyn) hns_pos
          have hpow : (‖y‖ ^ 2) ^ (-(((n : ℝ) + s) / 2)) = (‖y‖ ^ ((n : ℝ) + s))⁻¹ := by
            rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hyn.le, ← Real.rpow_neg hyn.le]
            congr 1; push_cast; ring
          rw [hpow] at hgam
          have hnorm_eq : (∫ v in Ioi (0 : ℝ), ‖Function.uncurry G1 (y, v)‖) =
              |Δ y| * ∫ v in Ioi (0 : ℝ), v ^ (((n : ℝ) + s) / 2 - 1) * Real.exp (-‖y‖ ^ 2 * v) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
            dsimp only [Function.uncurry, G1]
            rw [Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_pos (Real.rpow_pos_of_pos hv _), abs_of_pos (Real.exp_pos _)]
            ring_nf
          rw [hnorm_eq, hgam]
          dsimp only [Δ]
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hyn _), div_eq_mul_inv]
          ring
      · have hmeas : Measurable (Function.uncurry G1) := by
          unfold Function.uncurry G1 Δ L_eps; fun_prop
        exact hmeas.aestronglyMeasurable
    change (∫ y : Space n, ∫ v in Ioi (0 : ℝ), G1 y v) = _
    rw [MeasureTheory.integral_integral_swap hG1_prod]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    rw [← integral_const_mul]
    congr 1; funext y; dsimp only [G1]; ring
  -- Symmetrize Δ(y) inside the Gaussian integral
  have hsym : ∀ v : ℝ, 0 < v →
      (∫ y : Space n, Δ y * Real.exp (-v * ‖y‖ ^ 2)) =
        ∫ y : Space n, (L_eps ε x - L_eps ε (x + y)) * Real.exp (-v * ‖y‖ ^ 2) := by
    intro v hv
    have hint_base : ∀ z : Space n,
        Integrable (fun y : Space n => L_eps ε (x + y) * Real.exp (-v * ‖y‖ ^ 2)) volume := by
      intro _
      have hpoly := integrable_gaussian_nD_poly (n := n) hv
        (|Real.log ε| + Real.log (1 + ε) + 1 + ‖x‖) 1 0
      refine hpoly.mono' (by unfold L_eps; fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      have hb := L_eps_abs_bound hε (x + y)
      have hl : Real.log (1 + ‖x + y‖) ≤ ‖x + y‖ := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + ‖x + y‖)]
      have ht : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
      linarith
    have hint1 : Integrable (fun y : Space n => L_eps ε x * Real.exp (-v * ‖y‖ ^ 2)) volume := by
      simpa using (integrable_gaussian_nD_poly (n := n) hv 1 0 0).const_mul (L_eps ε x)
    have hint2 : Integrable (fun y : Space n => L_eps ε (x + y) * Real.exp (-v * ‖y‖ ^ 2)) volume :=
      hint_base x
    have hint3 : Integrable (fun y : Space n => L_eps ε (x - y) * Real.exp (-v * ‖y‖ ^ 2)) volume := by
      have h := hint2.comp_neg
      refine h.congr ?_
      filter_upwards with y
      simp [sub_eq_add_neg]
    have hneg_eq : (∫ y : Space n, L_eps ε (x - y) * Real.exp (-v * ‖y‖ ^ 2)) =
        ∫ y : Space n, L_eps ε (x + y) * Real.exp (-v * ‖y‖ ^ 2) := by
      rw [← MeasureTheory.integral_neg_eq_self
        (fun y : Space n => L_eps ε (x + y) * Real.exp (-v * ‖y‖ ^ 2)) volume]
      congr 1; funext y; simp [sub_eq_add_neg]
    have hsplit : (fun y : Space n => Δ y * Real.exp (-v * ‖y‖ ^ 2)) =
        (fun y : Space n => L_eps ε x * Real.exp (-v * ‖y‖ ^ 2) -
          (1 / 2 : ℝ) * (L_eps ε (x + y) * Real.exp (-v * ‖y‖ ^ 2) +
            L_eps ε (x - y) * Real.exp (-v * ‖y‖ ^ 2))) := by
      funext y; dsimp only [Δ]; ring
    have hint23 : Integrable (fun y : Space n => (1 / 2 : ℝ) *
        (L_eps ε (x + y) * Real.exp (-v * ‖y‖ ^ 2) + L_eps ε (x - y) * Real.exp (-v * ‖y‖ ^ 2))) volume :=
      (hint2.add hint3).const_mul (1 / 2 : ℝ)
    rw [hsplit, integral_sub hint1 hint23,
      integral_const_mul (1 / 2 : ℝ), integral_add hint2 hint3, hneg_eq]
    have hsplit2 : (fun y : Space n => (L_eps ε x - L_eps ε (x + y)) * Real.exp (-v * ‖y‖ ^ 2)) =
        (fun y : Space n => L_eps ε x * Real.exp (-v * ‖y‖ ^ 2) -
          L_eps ε (x + y) * Real.exp (-v * ‖y‖ ^ 2)) := by
      funext y; ring
    rw [hsplit2, integral_sub hint1 hint2]
    ring
  -- Substitute Step 4b into Step 4a
  let F : ℝ → ℝ → ℝ := fun v τ =>
    v ^ (s / 2 - 1) * τ⁻¹ *
      ((1 + τ) ^ (-(n : ℝ) / 2) * Real.exp (-v * τ * (ε ^ 2 + ‖x‖ ^ 2 / (1 + τ))) -
        Real.exp (-v * τ * (ε ^ 2 + ‖x‖ ^ 2)))
  have hstep2 : (∫ v in Ioi (0 : ℝ), v ^ (((n : ℝ) + s) / 2 - 1) *
      ∫ y : Space n, Δ y * Real.exp (-v * ‖y‖ ^ 2)) =
      ((1 / 2 : ℝ) * Real.pi ^ ((n : ℝ) / 2)) *
        ∫ v in Ioi (0 : ℝ), ∫ τ in Ioi (0 : ℝ), F v τ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    rw [hsym v hv, integral_gaussian_L_eps_sub hv hε x, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    have hv_comb : v ^ (((n : ℝ) + s) / 2 - 1) * v ^ (-(n : ℝ) / 2) = v ^ (s / 2 - 1) := by
      rw [← Real.rpow_add hv]; congr 1; ring
    set tail : ℝ := τ⁻¹ * ((1 + τ) ^ (-(n : ℝ) / 2) *
      Real.exp (-v * τ * (ε ^ 2 + ‖x‖ ^ 2 / (1 + τ))) - Real.exp (-v * τ * (ε ^ 2 + ‖x‖ ^ 2)))
    dsimp only [F]
    calc
      v ^ (((n : ℝ) + s) / 2 - 1) * ((1 / 2 : ℝ) * Real.pi ^ ((n : ℝ) / 2) * v ^ (-(n : ℝ) / 2) * tail)
        = (1 / 2 : ℝ) * Real.pi ^ ((n : ℝ) / 2) *
            ((v ^ (((n : ℝ) + s) / 2 - 1) * v ^ (-(n : ℝ) / 2)) * tail) := by ring
      _ = (1 / 2 : ℝ) * Real.pi ^ ((n : ℝ) / 2) * (v ^ (s / 2 - 1) * tail) := by rw [hv_comb]
      _ = (1 / 2 : ℝ) * Real.pi ^ ((n : ℝ) / 2) * (v ^ (s / 2 - 1) * τ⁻¹ *
            ((1 + τ) ^ (-(n : ℝ) / 2) * Real.exp (-v * τ * (ε ^ 2 + ‖x‖ ^ 2 / (1 + τ))) -
              Real.exp (-v * τ * (ε ^ 2 + ‖x‖ ^ 2)))) := by dsimp only [tail]; ring
  -- Step 4c: Swap (v, τ) via Fubini and evaluate v-integral
  have hF_prod : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    integrable_F_prod hn hs0 hs2 hε x
  have hstep3 : (∫ v in Ioi (0 : ℝ), ∫ τ in Ioi (0 : ℝ), F v τ) =
      Real.Gamma (s / 2) * ∫ τ in Ioi (0 : ℝ), τ ^ (-1 - s / 2) *
        ((1 + τ) ^ (-(n : ℝ) / 2) * (ε ^ 2 + ‖x‖ ^ 2 / (1 + τ)) ^ (-s / 2) -
          (ε ^ 2 + ‖x‖ ^ 2) ^ (-s / 2)) := by
    rw [MeasureTheory.integral_integral_swap hF_prod, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    have hτ0 : 0 < τ := hτ
    have hA0 : 0 < ε ^ 2 + ‖x‖ ^ 2 / (1 + τ) := by positivity
    have hB0 : 0 < ε ^ 2 + ‖x‖ ^ 2 := by positivity
    have hintA := integrableOn_Ioi_rpow_mul_exp (mul_pos hτ0 hA0) (show 0 < s / 2 by linarith)
    have hintB := integrableOn_Ioi_rpow_mul_exp (mul_pos hτ0 hB0) (show 0 < s / 2 by linarith)
    have heq : (fun v : ℝ => F v τ) =
        (fun v : ℝ => (τ⁻¹ * (1 + τ) ^ (-(n : ℝ) / 2)) *
            (v ^ (s / 2 - 1) * Real.exp (-(τ * (ε ^ 2 + ‖x‖ ^ 2 / (1 + τ))) * v)) -
          τ⁻¹ * (v ^ (s / 2 - 1) * Real.exp (-(τ * (ε ^ 2 + ‖x‖ ^ 2)) * v))) := by
      funext v; dsimp only [F]; ring_nf
    rw [heq, integral_sub (hintA.const_mul _) (hintB.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_Ioi_rpow_mul_exp (mul_pos hτ0 hA0) (show 0 < s / 2 by linarith),
      integral_Ioi_rpow_mul_exp (mul_pos hτ0 hB0) (show 0 < s / 2 by linarith),
      Real.mul_rpow hτ0.le hA0.le, Real.mul_rpow hτ0.le hB0.le, neg_div]
    have hτ_pow : τ⁻¹ * τ ^ (-s / 2) = τ ^ (-1 - s / 2) := by
      rw [← Real.rpow_neg_one τ, ← Real.rpow_add hτ0]; congr 1; ring
    rw [← hτ_pow]
    ring
  -- Assemble all four steps
  unfold OMA.S_mo_397681.fractionalLaplacian OMA.S_mo_397681.normalization K_kernel
  change _ * (∫ y : Space n, Δ y / ‖y‖ ^ ((n : ℝ) + s)) = _
  rw [hstep1, hstep2, hstep3, integral_tau_eq_K_integrand n hn hs0 hs2 hε ‖x‖]
  have hpi : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hsne : s ≠ 0 := hs0.ne'
  have hG1 : Real.Gamma (1 - s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hGns, hpi, hsne, hG1]

-- Section 5: Part 1 (pointwise formula for fractionalLaplacian of log ‖·‖ off the origin)

lemma L_eps_abs_unif_bound {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {z : Space n} (hz : z ≠ 0) :
    |L_eps ε z| ≤ (Metric.ball (0 : Space n) 1).indicator (fun w => |Real.log ‖w‖|) z +
      2 * Real.log (1 + ‖z‖) := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hlo : Real.log ‖z‖ ≤ L_eps ε z := by
    unfold L_eps
    have h1 : ‖z‖ ^ 2 ≤ ‖z‖ ^ 2 + ε ^ 2 := by linarith [sq_nonneg ε]
    have h2 : Real.log (‖z‖ ^ 2) ≤ Real.log (‖z‖ ^ 2 + ε ^ 2) :=
      Real.log_le_log (sq_pos_of_pos hz0) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have hhi : L_eps ε z ≤ Real.log (1 + ‖z‖) := by
    unfold L_eps
    have h1 : ‖z‖ ^ 2 + ε ^ 2 ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
    have h2 : Real.log (‖z‖ ^ 2 + ε ^ 2) ≤ Real.log ((1 + ‖z‖) ^ 2) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have hlog_nn : 0 ≤ Real.log (1 + ‖z‖) := Real.log_nonneg (by linarith)
  by_cases hball : ‖z‖ < 1
  · have hmem : z ∈ Metric.ball (0 : Space n) 1 := by
      rwa [Metric.mem_ball, dist_zero_right]
    rw [indicator_of_mem hmem, abs_le]
    constructor
    · linarith [neg_abs_le (Real.log ‖z‖)]
    · linarith [abs_nonneg (Real.log ‖z‖)]
  · push Not at hball
    have hnotmem : z ∉ Metric.ball (0 : Space n) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    rw [indicator_of_notMem hnotmem, zero_add, abs_le]
    have hlog_ge : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hball
    constructor <;> linarith

lemma part1_pointwise (n : ℕ) (s : ℝ) (hn : 1 ≤ n) (hs0 : 0 < s) (hs2 : s < 2)
    (x : Space n) (hx : x ≠ 0) :
    OMA.S_mo_397681.fractionalLaplacian n s (fun y => Real.log ‖y‖) x =
      OMA.S_mo_397681.coefficient n s / ‖x‖ ^ s := by
  have : Nontrivial (Space n) := nontrivial_space hn
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set r : ℝ := ‖x‖
  -- Limit via K_kernel
  have hlim1 : Tendsto (fun ε : ℝ => OMA.S_mo_397681.fractionalLaplacian n s (L_eps ε) x)
      (𝓝[>] 0) (𝓝 (OMA.S_mo_397681.coefficient n s / ‖x‖ ^ s)) := by
    refine (K_kernel_tendsto n hn hs0 hs2 hx).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (fracLap_L_eps_eq_K hn hs0 hs2 hε x).symm
  -- Direct DCT limit of fractionalLaplacian n s (L_eps ε) x as ε → 0+
  have hlim2 : Tendsto (fun ε : ℝ => OMA.S_mo_397681.fractionalLaplacian n s (L_eps ε) x)
      (𝓝[>] 0) (𝓝 (OMA.S_mo_397681.fractionalLaplacian n s (fun y => Real.log ‖y‖) x)) := by
    unfold OMA.S_mo_397681.fractionalLaplacian
    apply Tendsto.const_mul
    -- Construct dominating function g on Space n
    set R : ℝ := r / 3
    have hR : 0 < R := by dsimp only [R]; positivity
    set C_out : ℝ := |Real.log r| + 3 * Real.log (1 + r)
    let g1 : Space n → ℝ :=
      (Metric.ball 0 R).indicator (fun y => (7 / r ^ 2) * ‖y‖ ^ (-((n : ℝ) + s - 2)))
    let g2 : Space n → ℝ :=
      (Metric.ball 0 R)ᶜ.indicator (fun y =>
        C_out * ‖y‖ ^ (-((n : ℝ) + s)) + 2 * Real.log (1 + ‖y‖) * ‖y‖ ^ (-((n : ℝ) + s)))
    let g3 : Space n → ℝ :=
      fun y => (R ^ ((n : ℝ) + s))⁻¹ *
        (Metric.ball (0 : Space n) 1).indicator (fun w => |Real.log ‖w‖|) (x + y)
    let g4 : Space n → ℝ :=
      fun y => (R ^ ((n : ℝ) + s))⁻¹ *
        (Metric.ball (0 : Space n) 1).indicator (fun w => |Real.log ‖w‖|) (x - y)
    let g : Space n → ℝ := fun y => g1 y + g2 y + g3 y + g4 y
    have hg1 : Integrable g1 volume :=
      IntegrableOn.integrable_indicator
        ((integrableOn_ball_norm_rpow hn (α := (n : ℝ) + s - 2) (by linarith) hR).const_mul (7 / r ^ 2))
        measurableSet_ball
    have hg2 : Integrable g2 volume := by
      have ha := (integrableOn_compl_ball_norm_rpow (n := n) (α := (n : ℝ) + s) (by linarith) hR).const_mul C_out
      have hb := (integrableOn_compl_ball_log_mul_norm_rpow (n := n) (α := (n : ℝ) + s) (by linarith) hR).const_mul 2
      have hsum : IntegrableOn (fun y : Space n =>
          C_out * ‖y‖ ^ (-((n : ℝ) + s)) + 2 * Real.log (1 + ‖y‖) * ‖y‖ ^ (-((n : ℝ) + s)))
          (Metric.ball 0 R)ᶜ :=
        IntegrableOn.congr_fun (ha.add hb) (fun y _ => by simp [Pi.add_apply]; ring) measurableSet_ball.compl
      exact IntegrableOn.integrable_indicator hsum measurableSet_ball.compl
    have hlog_ind : Integrable ((Metric.ball (0 : Space n) 1).indicator (fun w => |Real.log ‖w‖|)) volume :=
      IntegrableOn.integrable_indicator (integrableOn_ball_abs_log hn zero_lt_one) measurableSet_ball
    have hg3 : Integrable g3 volume :=
      (hlog_ind.comp_add_left x).const_mul _
    have hg4 : Integrable g4 volume :=
      (hlog_ind.comp_sub_left x).const_mul _
    have hg : Integrable g volume := ((hg1.add hg2).add hg3).add hg4
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε _
      unfold L_eps
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hne0 : ∀ᵐ y : Space n, y ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
      have hne1 : ∀ᵐ y : Space n, x + y ≠ 0 := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (-x))] with y hy h
        exact hy (eq_neg_of_add_eq_zero_right h)
      have hne2 : ∀ᵐ y : Space n, x - y ≠ 0 := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy h
        exact hy (sub_eq_zero.mp h).symm
      filter_upwards [hne0, hne1, hne2] with y hy0 hy1 hy2
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hg1_nn : 0 ≤ g1 y := indicator_nonneg (fun _ _ => by positivity) _
      have hg2_nn : 0 ≤ g2 y := indicator_nonneg (fun z _ => by
        have hC : 0 ≤ C_out := by
          dsimp only [C_out]
          have := Real.log_nonneg (show 1 ≤ 1 + r by linarith)
          linarith [abs_nonneg (Real.log r)]
        have hlogz : 0 ≤ Real.log (1 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
        positivity) _
      have hg3_nn : 0 ≤ g3 y :=
        mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => abs_nonneg _) _)
      have hg4_nn : 0 ≤ g4 y :=
        mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => abs_nonneg _) _)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hyn _)]
      by_cases hyR : ‖y‖ < R
      · have hmem : y ∈ Metric.ball (0 : Space n) R := by rwa [Metric.mem_ball, dist_zero_right]
        have hy_sq : ‖y‖ ^ 2 ≤ (‖x‖ ^ 2 + ε ^ 2) / 8 := by
          have : ‖y‖ ^ 2 ≤ r ^ 2 / 9 := by
            dsimp only [R] at hyR
            nlinarith [norm_nonneg y]
          dsimp only [r] at this
          nlinarith [sq_nonneg ε]
        have hd := L_eps_second_diff_bound (ε := ε) x y (by positivity) hy_sq
        have hdiv : 7 * ‖y‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤ (7 / r ^ 2) * ‖y‖ ^ 2 := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hr)
            (by dsimp only [r]; linarith [sq_nonneg ε])
        have hpow : ‖y‖ ^ 2 / ‖y‖ ^ ((n : ℝ) + s) = ‖y‖ ^ (-((n : ℝ) + s - 2)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hyn.le, ← Real.rpow_natCast ‖y‖ 2,
            ← Real.rpow_add hyn]
          congr 1; push_cast; ring
        have hle1 : |L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2| / ‖y‖ ^ ((n : ℝ) + s) ≤ g1 y := by
          dsimp only [g1]
          rw [indicator_of_mem hmem]
          calc
            _ ≤ ((7 / r ^ 2) * ‖y‖ ^ 2) / ‖y‖ ^ ((n : ℝ) + s) :=
              div_le_div_of_nonneg_right (hd.trans hdiv) (by positivity)
            _ = (7 / r ^ 2) * (‖y‖ ^ 2 / ‖y‖ ^ ((n : ℝ) + s)) := by ring
            _ = (7 / r ^ 2) * ‖y‖ ^ (-((n : ℝ) + s - 2)) := by rw [hpow]
        dsimp only [g]
        linarith
      · push Not at hyR
        have hmemc : y ∈ (Metric.ball (0 : Space n) R)ᶜ := by
          rw [mem_compl_iff, Metric.mem_ball, dist_zero_right]; linarith
        have hinv_le : (‖y‖ ^ ((n : ℝ) + s))⁻¹ ≤ (R ^ ((n : ℝ) + s))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hR _) (Real.rpow_le_rpow hR.le hyR (by positivity))
        have hlog_add : ∀ z : Space n, Real.log (1 + ‖z‖) ≤ Real.log (1 + r) + Real.log (1 + ‖z - x‖) := by
          intro z
          have htri : 1 + ‖z‖ ≤ (1 + r) * (1 + ‖z - x‖) := by
            have h' : ‖z‖ ≤ r + ‖z - x‖ := by
              dsimp only [r]; simpa using norm_add_le x (z - x)
            nlinarith [norm_nonneg x, norm_nonneg (z - x)]
          calc
            Real.log (1 + ‖z‖) ≤ Real.log ((1 + r) * (1 + ‖z - x‖)) :=
              Real.log_le_log (by positivity) htri
            _ = Real.log (1 + r) + Real.log (1 + ‖z - x‖) :=
              Real.log_mul (by positivity) (by positivity)
        have hbx : |L_eps ε x| ≤ |Real.log r| + Real.log (1 + r) := by
          have hlo : Real.log r ≤ L_eps ε x := by
            unfold L_eps
            have h2 := Real.log_le_log (sq_pos_of_pos hr) (show ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + ε ^ 2 by linarith [sq_nonneg ε])
            rw [Real.log_pow] at h2; push_cast at h2; dsimp only [r]; linarith
          have hhi : L_eps ε x ≤ Real.log (1 + r) := by
            unfold L_eps
            have h2 := Real.log_le_log (by positivity) (show ‖x‖ ^ 2 + ε ^ 2 ≤ (1 + ‖x‖) ^ 2 by
              nlinarith [norm_nonneg x, hε.1, hε.2])
            rw [Real.log_pow] at h2; push_cast at h2; dsimp only [r]; linarith
          have hlr : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
          rw [abs_le]
          constructor <;> linarith [neg_abs_le (Real.log r), abs_nonneg (Real.log r)]
        have hb1 := L_eps_abs_unif_bound hε.1 hε.2 hy1
        have hb2 := L_eps_abs_unif_bound hε.1 hε.2 hy2
        have hl1 : Real.log (1 + ‖x + y‖) ≤ Real.log (1 + r) + Real.log (1 + ‖y‖) := by
          simpa using hlog_add (x + y)
        have hl2 : Real.log (1 + ‖x - y‖) ≤ Real.log (1 + r) + Real.log (1 + ‖y‖) := by
          have h := hlog_add (x - y)
          have hnorm : ‖x - y - x‖ = ‖y‖ := by rw [show x - y - x = -y by abel, norm_neg]
          rwa [hnorm] at h
        set I1 : ℝ := (Metric.ball (0 : Space n) 1).indicator (fun w => |Real.log ‖w‖|) (x + y)
        set I2 : ℝ := (Metric.ball (0 : Space n) 1).indicator (fun w => |Real.log ‖w‖|) (x - y)
        have hI1 : 0 ≤ I1 := indicator_nonneg (fun _ _ => abs_nonneg _) _
        have hI2 : 0 ≤ I2 := indicator_nonneg (fun _ _ => abs_nonneg _) _
        have hnum : |L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2| ≤
            C_out + 2 * Real.log (1 + ‖y‖) + I1 + I2 := by
          have htri : |L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2| ≤
              |L_eps ε x| + (|L_eps ε (x + y)| + |L_eps ε (x - y)|) / 2 := by
            calc
              _ ≤ |L_eps ε x| + |(L_eps ε (x + y) + L_eps ε (x - y)) / 2| := abs_sub _ _
              _ = |L_eps ε x| + |L_eps ε (x + y) + L_eps ε (x - y)| / 2 := by
                  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              _ ≤ |L_eps ε x| + (|L_eps ε (x + y)| + |L_eps ε (x - y)|) / 2 := by
                  linarith [abs_add_le (L_eps ε (x + y)) (L_eps ε (x - y))]
          dsimp only [C_out]
          linarith
        have hle_out : |L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2| / ‖y‖ ^ ((n : ℝ) + s) ≤
            g2 y + g3 y + g4 y := by
          dsimp only [g2, g3, g4]
          rw [indicator_of_mem hmemc]
          have h1 : (I1 + I2) / ‖y‖ ^ ((n : ℝ) + s) ≤ (R ^ ((n : ℝ) + s))⁻¹ * I1 + (R ^ ((n : ℝ) + s))⁻¹ * I2 := by
            rw [div_eq_mul_inv, mul_comm, ← mul_add]
            exact mul_le_mul_of_nonneg_right hinv_le (add_nonneg hI1 hI2)
          have h2 : (C_out + 2 * Real.log (1 + ‖y‖)) / ‖y‖ ^ ((n : ℝ) + s) =
              C_out * ‖y‖ ^ (-((n : ℝ) + s)) + 2 * Real.log (1 + ‖y‖) * ‖y‖ ^ (-((n : ℝ) + s)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hyn.le]; ring
          have h3 := div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hyn.le ((n : ℝ) + s))
          rw [add_assoc (C_out + 2 * Real.log (1 + ‖y‖)), add_div (C_out + 2 * Real.log (1 + ‖y‖)), h2] at h3
          linarith
        dsimp only [g]
        linarith
    · -- Pointwise convergence as ε → 0+ for a.e. y
      have hne0 : ∀ᵐ y : Space n, y ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
      have hne1 : ∀ᵐ y : Space n, x + y ≠ 0 := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (-x))] with y hy h
        exact hy (eq_neg_of_add_eq_zero_right h)
      have hne2 : ∀ᵐ y : Space n, x - y ≠ 0 := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy h
        exact hy (sub_eq_zero.mp h).symm
      filter_upwards [hne0, hne1, hne2] with y _ hy1 hy2
      have hL_lim : ∀ z : Space n, z ≠ 0 → Tendsto (fun ε : ℝ => L_eps ε z) (𝓝[>] 0) (𝓝 (Real.log ‖z‖)) := by
        intro z hz
        have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hcont : ContinuousAt (fun ε : ℝ => L_eps ε z) 0 := by
          unfold L_eps
          exact continuousAt_const.mul
            (((continuousAt_const.add (continuousAt_id.pow 2)).log (by simp [hz0.ne'])))
        have hval : L_eps 0 z = Real.log ‖z‖ := by
          unfold L_eps
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.log_pow]
          push_cast; ring
        rw [← hval]
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      exact (((hL_lim x hx).sub (((hL_lim (x + y) hy1).add (hL_lim (x - y) hy2)).div_const 2)).div_const _)
  exact tendsto_nhds_unique hlim2 hlim1

-- Section 6: Distributional symmetry, Part 2 (s < n), Part 3 (n = 1, 1 ≤ s < 2), and OMA.solution

noncomputable def T_trunc (n : ℕ) (s δ : ℝ) (u : Space n → ℝ) (x : Space n) : ℝ :=
  OMA.S_mo_397681.normalization n s *
    ∫ y in (Metric.ball (0 : Space n) δ)ᶜ,
      (u x - (u (x + y) + u (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)

lemma phi_second_diff_bound {n : ℕ} {φ : Space n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ x y : Space n,
      |φ x - (φ (x + y) + φ (x - y)) / 2| ≤ M₂ * ‖y‖ ^ 2 := by
  let g : Fin n → Space n → ℝ := fun i z => fderiv ℝ φ z (EuclideanSpace.single i 1)
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by decide)
  have hg_cd : ∀ i : Fin n, ContDiff ℝ 1 (g i) := fun i => h1.clm_apply contDiff_const
  have hpart : ∀ i j : Fin n, ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Space n,
      |fderiv ℝ (g i) z (EuclideanSpace.single j 1)| ≤ M := by
    intro i j
    have hcont : Continuous (fun z : Space n => fderiv ℝ (g i) z (EuclideanSpace.single j 1)) :=
      ((hg_cd i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    obtain ⟨M, hM⟩ := hsupp.isCompact.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
    by_cases hz : z ∈ tsupport φ
    · have := hM z hz; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
    · have hzero : fderiv ℝ (g i) z = 0 := by
        have hopen : IsOpen (tsupport φ)ᶜ := isClosed_tsupport φ |>.isOpen_compl
        have hnhds : (tsupport φ)ᶜ ∈ nhds z := hopen.mem_nhds hz
        have hgeq : g i =ᶠ[nhds z] 0 := by
          filter_upwards [hnhds] with w hw
          have hφeq : φ =ᶠ[nhds w] 0 := by
            filter_upwards [hopen.mem_nhds hw] with u hu
            exact image_eq_zero_of_notMem_tsupport hu
          have hfd : fderiv ℝ φ w = 0 := by
            rw [hφeq.fderiv_eq]; exact fderiv_const_apply 0
          dsimp only [g]; rw [hfd]; rfl
        rw [hgeq.fderiv_eq]; exact fderiv_const_apply 0
      rw [hzero, zero_apply, abs_zero]
      exact le_max_right _ _
  choose M hM0 hM using hpart
  set M₂ : ℝ := ∑ i : Fin n, ∑ j : Fin n, M i j
  have hM₂ : 0 ≤ M₂ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hM0 i j
  refine ⟨M₂, hM₂, fun x y => ?_⟩
  have hcoord : ∀ (f : Space n → ℝ) (z v : Space n),
      fderiv ℝ f z v = ∑ j : Fin n, v j * fderiv ℝ f z (EuclideanSpace.single j 1) := by
    intro f z v
    have hv : v = ∑ j : Fin n, (v j) • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  have hg_lip : ∀ (i : Fin n) (a b : Space n),
      |g i a - g i b| ≤ (∑ j : Fin n, M i j) * ‖a - b‖ := by
    intro i a b
    let k : ℝ → ℝ := fun t => g i (b + t • (a - b))
    have hk_deriv : ∀ t : ℝ, HasDerivAt k (fderiv ℝ (g i) (b + t • (a - b)) (a - b)) t := by
      intro t
      have hl : HasDerivAt (fun z : ℝ => b + z • (a - b)) (a - b) t := by
        simpa using ((hasDerivAt_id t).smul_const (a - b)).const_add b
      exact ((hg_cd i).differentiable one_ne_zero (b + t • (a - b))).hasFDerivAt.comp_hasDerivAt t hl
    obtain ⟨θ, _, hMVT⟩ := exists_deriv_eq_slope k zero_lt_one
      (fun t _ => (hk_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hk_deriv t).differentiableAt.differentiableWithinAt)
    have hd : deriv k θ = fderiv ℝ (g i) (b + θ • (a - b)) (a - b) := (hk_deriv θ).deriv
    rw [hd, sub_zero, div_one] at hMVT
    have hk_sub : g i a - g i b = k 1 - k 0 := by dsimp only [k]; simp
    rw [hk_sub, ← hMVT, hcoord (g i)]
    calc
      |∑ j : Fin n, (a - b) j * fderiv ℝ (g i) (b + θ • (a - b)) (EuclideanSpace.single j 1)|
        ≤ ∑ j : Fin n, |(a - b) j * fderiv ℝ (g i) (b + θ • (a - b)) (EuclideanSpace.single j 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, M i j * ‖a - b‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, mul_comm]
          have hj : |(a - b) j| ≤ ‖a - b‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a - b) j
          exact mul_le_mul (hM i j _) hj (abs_nonneg _) (hM0 i j)
      _ = (∑ j : Fin n, M i j) * ‖a - b‖ := (Finset.sum_mul _ _ _).symm
  let h : ℝ → ℝ := fun t => φ (x + t • y) + φ (x - t • y)
  have hderiv : ∀ t : ℝ, HasDerivAt h
      (∑ i : Fin n, y i * (g i (x + t • y) - g i (x - t • y))) t := by
    intro t
    have ha : HasDerivAt (fun z : ℝ => x + z • y) y t := by
      simpa using ((hasDerivAt_id t).smul_const y).const_add x
    have hb : HasDerivAt (fun z : ℝ => x - z • y) (-y) t := by
      have h1' : HasDerivAt (fun z : ℝ => x + z • (-y)) (-y) t := by
        simpa using ((hasDerivAt_id t).smul_const (-y)).const_add x
      refine h1'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [smul_neg, sub_eq_add_neg]
    have hfa : HasDerivAt (fun z : ℝ => φ (x + z • y)) ((fderiv ℝ φ (x + t • y)) y) t :=
      (hφ.differentiable (by simp) (x + t • y)).hasFDerivAt.comp_hasDerivAt t ha
    have hfb : HasDerivAt (fun z : ℝ => φ (x - z • y)) ((fderiv ℝ φ (x - t • y)) (-y)) t :=
      (hφ.differentiable (by simp) (x - t • y)).hasFDerivAt.comp_hasDerivAt t hb
    refine (hfa.add hfb).congr_deriv ?_
    rw [map_neg, hcoord φ (x + t • y) y, hcoord φ (x - t • y) y, ← sub_eq_add_neg,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by dsimp only [g]; ring
  obtain ⟨c, hc, hMVT⟩ := exists_deriv_eq_slope h zero_lt_one
    (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
  have hdc : deriv h c = ∑ i : Fin n, y i * (g i (x + c • y) - g i (x - c • y)) := (hderiv c).deriv
  rw [hdc, sub_zero, div_one] at hMVT
  have hsub_eq : φ x - (φ (x + y) + φ (x - y)) / 2 = -(1 / 2 : ℝ) * (h 1 - h 0) := by
    dsimp only [h]; simp; ring
  rw [hsub_eq, ← hMVT, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hdiff_v : ‖(x + c • y) - (x - c • y)‖ ≤ 2 * ‖y‖ := by
    have hv : (x + c • y) - (x - c • y) = (2 * c) • y := by
      rw [add_sub_sub_cancel, ← add_smul, two_mul]
    rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hc.1])]
    nlinarith [hc.2, norm_nonneg y]
  have hsum_bd : |∑ i : Fin n, y i * (g i (x + c • y) - g i (x - c • y))| ≤ 2 * M₂ * ‖y‖ ^ 2 := by
    calc
      |∑ i : Fin n, y i * (g i (x + c • y) - g i (x - c • y))|
        ≤ ∑ i : Fin n, |y i * (g i (x + c • y) - g i (x - c • y))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, 2 * (∑ j : Fin n, M i j) * ‖y‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          have hyi : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
          have hSnn : 0 ≤ ∑ j : Fin n, M i j := Finset.sum_nonneg fun j _ => hM0 i j
          have hgi : |g i (x + c • y) - g i (x - c • y)| ≤ 2 * (∑ j : Fin n, M i j) * ‖y‖ := by
            calc
              _ ≤ (∑ j : Fin n, M i j) * ‖(x + c • y) - (x - c • y)‖ := hg_lip i _ _
              _ ≤ (∑ j : Fin n, M i j) * (2 * ‖y‖) := mul_le_mul_of_nonneg_left hdiff_v hSnn
              _ = 2 * (∑ j : Fin n, M i j) * ‖y‖ := by ring
          calc
            |y i| * |g i (x + c • y) - g i (x - c • y)|
              ≤ ‖y‖ * (2 * (∑ j : Fin n, M i j) * ‖y‖) := mul_le_mul hyi hgi (abs_nonneg _) (norm_nonneg y)
            _ = 2 * (∑ j : Fin n, M i j) * ‖y‖ ^ 2 := by ring
      _ = 2 * M₂ * ‖y‖ ^ 2 := by
          dsimp only [M₂]
          rw [Finset.mul_sum, Finset.sum_mul]
  linarith

lemma T_trunc_phi_bounds {n : ℕ} {s : ℝ} (hn : 1 ≤ n) (hs0 : 0 < s) (hs2 : s < 2)
    {φ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    ∃ (R₀ C₁ C₂ : ℝ), 1 ≤ R₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      tsupport φ ⊆ Metric.ball (0 : Space n) R₀ ∧
      (∀ (δ : ℝ) (x : Space n), 0 ≤ δ → |T_trunc n s δ φ x| ≤ C₁) ∧
      (∀ (δ : ℝ) (x : Space n), 0 ≤ δ → 2 * R₀ ≤ ‖x‖ →
        |T_trunc n s δ φ x| ≤ C₂ * ‖x‖ ^ (-((n : ℝ) + s))) := by
  have : Nontrivial (Space n) := nontrivial_space hn
  obtain ⟨M₀, hM₀⟩ := hsupp.exists_bound_of_continuous hφ.continuous
  obtain ⟨M₂, hM₂, h2nd⟩ := phi_second_diff_bound hφ hsupp
  obtain ⟨R, hRsub⟩ := hsupp.isBounded.subset_ball (0 : Space n)
  set R₀ : ℝ := max R 1
  have hR₀1 : 1 ≤ R₀ := le_max_right R 1
  have hR₀_sub : tsupport φ ⊆ Metric.ball (0 : Space n) R₀ :=
    hRsub.trans (Metric.ball_subset_ball (le_max_left R 1))
  have hnorm_pos : 0 ≤ |OMA.S_mo_397681.normalization n s| := abs_nonneg _
  -- Integrable bound for all x, uniformly in δ ≥ 0
  let g_unif : Space n → ℝ := fun y =>
    (Metric.ball (0 : Space n) 1).indicator (fun w => M₂ * ‖w‖ ^ (-((n : ℝ) + s - 2))) y +
    (Metric.ball (0 : Space n) 1)ᶜ.indicator (fun w => (2 * max M₀ 0) * ‖w‖ ^ (-((n : ℝ) + s))) y
  have hg_int : Integrable g_unif volume := by
    have h1 := IntegrableOn.integrable_indicator
      ((integrableOn_ball_norm_rpow hn (α := (n : ℝ) + s - 2) (by linarith) zero_lt_one).const_mul M₂)
      measurableSet_ball
    have h2 := IntegrableOn.integrable_indicator
      ((integrableOn_compl_ball_norm_rpow (n := n) (α := (n : ℝ) + s) (by linarith) zero_lt_one).const_mul (2 * max M₀ 0))
      measurableSet_ball.compl
    exact h1.add h2
  set C₁ : ℝ := |OMA.S_mo_397681.normalization n s| * ∫ y : Space n, g_unif y
  have hg_nn : ∀ y : Space n, 0 ≤ g_unif y := fun y =>
    add_nonneg (indicator_nonneg (fun _ _ => by positivity) y)
      (indicator_nonneg (fun _ _ => by positivity) y)
  have hC₁ : 0 ≤ C₁ := mul_nonneg hnorm_pos (integral_nonneg hg_nn)
  have hφ_int : Integrable (fun z : Space n => |φ z|) volume :=
    (hφ.continuous.integrable_of_hasCompactSupport hsupp).norm
  set C₂ : ℝ := |OMA.S_mo_397681.normalization n s| * ((2 : ℝ) ^ ((n : ℝ) + s) * ∫ z : Space n, |φ z|)
  have hC₂ : 0 ≤ C₂ := mul_nonneg hnorm_pos (mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _))
  refine ⟨R₀, C₁, C₂, hR₀1, hC₁, hC₂, hR₀_sub, ?_, ?_⟩
  · -- Uniform bound |T_trunc n s δ φ x| ≤ C₁
    intro δ x _
    unfold T_trunc
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ hnorm_pos
    have hdom : ∀ᵐ y : Space n ∂volume.restrict (Metric.ball (0 : Space n) δ)ᶜ,
        ‖(φ x - (φ (x + y) + φ (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)‖ ≤ g_unif y := by
      have hne0 : ∀ᵐ y : Space n, y ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
      filter_upwards [ae_restrict_of_ae hne0] with y hy0
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hyn _)]
      by_cases hy1 : ‖y‖ < 1
      · have hmem : y ∈ Metric.ball (0 : Space n) 1 := by rwa [Metric.mem_ball, dist_zero_right]
        have hpow : ‖y‖ ^ 2 / ‖y‖ ^ ((n : ℝ) + s) = ‖y‖ ^ (-((n : ℝ) + s - 2)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hyn.le, ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_add hyn]
          congr 1; push_cast; ring
        have h1' : |φ x - (φ (x + y) + φ (x - y)) / 2| / ‖y‖ ^ ((n : ℝ) + s) ≤
            M₂ * ‖y‖ ^ (-((n : ℝ) + s - 2)) := by
          calc
            _ ≤ (M₂ * ‖y‖ ^ 2) / ‖y‖ ^ ((n : ℝ) + s) :=
              div_le_div_of_nonneg_right (h2nd x y) (by positivity)
            _ = M₂ * (‖y‖ ^ 2 / ‖y‖ ^ ((n : ℝ) + s)) := by ring
            _ = M₂ * ‖y‖ ^ (-((n : ℝ) + s - 2)) := by rw [hpow]
        dsimp only [g_unif]
        rw [indicator_of_mem hmem]
        linarith [indicator_nonneg (s := (Metric.ball (0 : Space n) 1)ᶜ)
          (f := fun w => (2 * max M₀ 0) * ‖w‖ ^ (-((n : ℝ) + s))) (fun _ _ => by positivity) y]
      · push Not at hy1
        have hmemc : y ∈ (Metric.ball (0 : Space n) 1)ᶜ := by
          rw [mem_compl_iff, Metric.mem_ball, dist_zero_right]; linarith
        have hbd : |φ x - (φ (x + y) + φ (x - y)) / 2| ≤ 2 * max M₀ 0 := by
          have h0 : |φ x| ≤ max M₀ 0 := by
            have := hM₀ x; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left M₀ 0)
          have h1 : |φ (x + y)| ≤ max M₀ 0 := by
            have := hM₀ (x + y); rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left M₀ 0)
          have h2 : |φ (x - y)| ≤ max M₀ 0 := by
            have := hM₀ (x - y); rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left M₀ 0)
          calc
            _ ≤ |φ x| + |(φ (x + y) + φ (x - y)) / 2| := abs_sub _ _
            _ = |φ x| + |φ (x + y) + φ (x - y)| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ |φ x| + (|φ (x + y)| + |φ (x - y)|) / 2 := by linarith [abs_add_le (φ (x + y)) (φ (x - y))]
            _ ≤ 2 * max M₀ 0 := by linarith
        dsimp only [g_unif]
        rw [indicator_of_mem hmemc]
        have h2' : |φ x - (φ (x + y) + φ (x - y)) / 2| / ‖y‖ ^ ((n : ℝ) + s) ≤
            (2 * max M₀ 0) * ‖y‖ ^ (-((n : ℝ) + s)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hyn.le]
          exact mul_le_mul_of_nonneg_right hbd (by positivity)
        linarith [indicator_nonneg (s := Metric.ball (0 : Space n) 1)
          (f := fun w => M₂ * ‖w‖ ^ (-((n : ℝ) + s - 2))) (fun _ _ => by positivity) y]
    calc
      |∫ y in (Metric.ball (0 : Space n) δ)ᶜ, (φ x - (φ (x + y) + φ (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)|
        ≤ ∫ y in (Metric.ball (0 : Space n) δ)ᶜ, ‖(φ x - (φ (x + y) + φ (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)‖ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun y : Space n => (φ x - (φ (x + y) + φ (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s))
      _ ≤ ∫ y in (Metric.ball (0 : Space n) δ)ᶜ, g_unif y :=
          integral_mono_ae ((hg_int.integrableOn.mono' (by
            have hmeas : Measurable (fun y : Space n => (φ x - (φ (x + y) + φ (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)) :=
              (continuous_const.sub (((hφ.continuous.comp (continuous_const.add continuous_id)).add
                (hφ.continuous.comp (continuous_const.sub continuous_id))).div_const 2)).measurable.div
                (by fun_prop)
            exact hmeas.aestronglyMeasurable) hdom).norm) hg_int.integrableOn hdom
      _ ≤ ∫ y : Space n, g_unif y :=
          setIntegral_le_integral hg_int (ae_of_all _ hg_nn)
  · -- Tail decay for 2 * R₀ ≤ ‖x‖, uniformly in δ ≥ 0
    intro δ x _ hxR
    unfold T_trunc
    rw [abs_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hnorm_pos
    have hx_pos : 0 < ‖x‖ := by linarith
    have hφx : φ x = 0 := by
      by_contra hne
      have hmem : x ∈ Metric.ball (0 : Space n) R₀ := hR₀_sub (subset_tsupport φ hne)
      rw [Metric.mem_ball, dist_zero_right] at hmem
      linarith
    have hpt : ∀ y : Space n,
        ‖(φ x - (φ (x + y) + φ (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)‖ ≤
          (2 : ℝ) ^ ((n : ℝ) + s) * ‖x‖ ^ (-((n : ℝ) + s)) * ((|φ (x + y)| + |φ (x - y)|) / 2) := by
      intro y
      rw [hφx, zero_sub, Real.norm_eq_abs, abs_div, abs_neg, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
      have hterm : ∀ z : Space n, ‖z‖ ≤ ‖x‖ →
          |φ (x + y)| / ‖y‖ ^ ((n : ℝ) + s) ≤ (2 : ℝ) ^ ((n : ℝ) + s) * ‖x‖ ^ (-((n : ℝ) + s)) * |φ (x + y)| := by
        intro _ _
        by_cases h0 : φ (x + y) = 0
        · simp [h0]
        · have hmem : x + y ∈ Metric.ball (0 : Space n) R₀ := hR₀_sub (subset_tsupport φ h0)
          rw [Metric.mem_ball, dist_zero_right] at hmem
          have hy_ge : ‖x‖ / 2 ≤ ‖y‖ := by
            have htri : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
              simpa [add_sub_cancel_right] using norm_sub_le (x + y) y
            linarith
          have hy_pos : 0 < ‖y‖ := by linarith
          have hpow : (‖y‖ ^ ((n : ℝ) + s))⁻¹ ≤ (2 : ℝ) ^ ((n : ℝ) + s) * ‖x‖ ^ (-((n : ℝ) + s)) := by
            have h1 : (‖x‖ / 2) ^ ((n : ℝ) + s) ≤ ‖y‖ ^ ((n : ℝ) + s) :=
              Real.rpow_le_rpow (by positivity) hy_ge (by positivity)
            have h2 : (‖y‖ ^ ((n : ℝ) + s))⁻¹ ≤ ((‖x‖ / 2) ^ ((n : ℝ) + s))⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) h1
            have h3 : ((‖x‖ / 2) ^ ((n : ℝ) + s))⁻¹ = (2 : ℝ) ^ ((n : ℝ) + s) * ‖x‖ ^ (-((n : ℝ) + s)) := by
              rw [Real.div_rpow hx_pos.le (by norm_num), inv_div, div_eq_mul_inv,
                ← Real.rpow_neg hx_pos.le]
            exact h2.trans_eq h3
          rw [div_eq_mul_inv, mul_comm |φ (x + y)|]
          exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
      have hterm2 : |φ (x - y)| / ‖y‖ ^ ((n : ℝ) + s) ≤
          (2 : ℝ) ^ ((n : ℝ) + s) * ‖x‖ ^ (-((n : ℝ) + s)) * |φ (x - y)| := by
        by_cases h0 : φ (x - y) = 0
        · simp [h0]
        · have hmem : x - y ∈ Metric.ball (0 : Space n) R₀ := hR₀_sub (subset_tsupport φ h0)
          rw [Metric.mem_ball, dist_zero_right] at hmem
          have hy_ge : ‖x‖ / 2 ≤ ‖y‖ := by
            have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
              simpa [sub_add_cancel] using norm_add_le (x - y) y
            linarith
          have hpow : (‖y‖ ^ ((n : ℝ) + s))⁻¹ ≤ (2 : ℝ) ^ ((n : ℝ) + s) * ‖x‖ ^ (-((n : ℝ) + s)) := by
            have h1 : (‖x‖ / 2) ^ ((n : ℝ) + s) ≤ ‖y‖ ^ ((n : ℝ) + s) :=
              Real.rpow_le_rpow (by positivity) hy_ge (by positivity)
            have h2 : (‖y‖ ^ ((n : ℝ) + s))⁻¹ ≤ ((‖x‖ / 2) ^ ((n : ℝ) + s))⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) h1
            have h3 : ((‖x‖ / 2) ^ ((n : ℝ) + s))⁻¹ = (2 : ℝ) ^ ((n : ℝ) + s) * ‖x‖ ^ (-((n : ℝ) + s)) := by
              rw [Real.div_rpow hx_pos.le (by norm_num), inv_div, div_eq_mul_inv,
                ← Real.rpow_neg hx_pos.le]
            exact h2.trans_eq h3
          rw [div_eq_mul_inv, mul_comm |φ (x - y)|]
          exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
      have h1 := hterm x le_rfl
      calc
        |φ (x + y) + φ (x - y)| / 2 / ‖y‖ ^ ((n : ℝ) + s)
          ≤ (|φ (x + y)| + |φ (x - y)|) / 2 / ‖y‖ ^ ((n : ℝ) + s) := by
            apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg y) _)
            exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
        _ = (|φ (x + y)| / ‖y‖ ^ ((n : ℝ) + s) + |φ (x - y)| / ‖y‖ ^ ((n : ℝ) + s)) / 2 := by ring
        _ ≤ ((2 : ℝ) ^ ((n : ℝ) + s) * ‖x‖ ^ (-((n : ℝ) + s)) * |φ (x + y)| +
            (2 : ℝ) ^ ((n : ℝ) + s) * ‖x‖ ^ (-((n : ℝ) + s)) * |φ (x - y)|) / 2 :=
            div_le_div_of_nonneg_right (add_le_add h1 hterm2) (by norm_num)
        _ = (2 : ℝ) ^ ((n : ℝ) + s) * ‖x‖ ^ (-((n : ℝ) + s)) * ((|φ (x + y)| + |φ (x - y)|) / 2) := by ring
    have hdom_int : Integrable (fun y : Space n =>
        (2 : ℝ) ^ ((n : ℝ) + s) * ‖x‖ ^ (-((n : ℝ) + s)) * ((|φ (x + y)| + |φ (x - y)|) / 2)) volume := by
      have ha : Integrable (fun y : Space n => |φ (x + y)|) volume := hφ_int.comp_add_left x
      have hb : Integrable (fun y : Space n => |φ (x - y)|) volume := hφ_int.comp_sub_left x
      exact ((ha.add hb).div_const 2).const_mul _
    have hdom_eval : (∫ y : Space n,
        (2 : ℝ) ^ ((n : ℝ) + s) * ‖x‖ ^ (-((n : ℝ) + s)) * ((|φ (x + y)| + |φ (x - y)|) / 2)) =
        (2 : ℝ) ^ ((n : ℝ) + s) * (∫ z : Space n, |φ z|) * ‖x‖ ^ (-((n : ℝ) + s)) := by
      rw [integral_const_mul, integral_div]
      have ha : Integrable (fun y : Space n => |φ (x + y)|) volume := hφ_int.comp_add_left x
      have hb : Integrable (fun y : Space n => |φ (x - y)|) volume := hφ_int.comp_sub_left x
      rw [integral_add ha hb,
        MeasureTheory.integral_add_left_eq_self (fun z : Space n => |φ z|) x,
        MeasureTheory.integral_sub_left_eq_self (fun z : Space n => |φ z|) volume x]
      ring
    have hmeas_int : AEStronglyMeasurable (fun y : Space n =>
        (φ x - (φ (x + y) + φ (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s))
        (volume.restrict (Metric.ball (0 : Space n) δ)ᶜ) := by
      have hmeas : Measurable (fun y : Space n => (φ x - (φ (x + y) + φ (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)) :=
        (continuous_const.sub (((hφ.continuous.comp (continuous_const.add continuous_id)).add
          (hφ.continuous.comp (continuous_const.sub continuous_id))).div_const 2)).measurable.div
          (by fun_prop)
      exact hmeas.aestronglyMeasurable
    calc
      |∫ y in (Metric.ball (0 : Space n) δ)ᶜ, (φ x - (φ (x + y) + φ (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)|
        ≤ ∫ y in (Metric.ball (0 : Space n) δ)ᶜ, ‖(φ x - (φ (x + y) + φ (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)‖ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun y : Space n => (φ x - (φ (x + y) + φ (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s))
      _ ≤ ∫ y in (Metric.ball (0 : Space n) δ)ᶜ,
            (2 : ℝ) ^ ((n : ℝ) + s) * ‖x‖ ^ (-((n : ℝ) + s)) * ((|φ (x + y)| + |φ (x - y)|) / 2) :=
          integral_mono_ae ((hdom_int.integrableOn.mono' hmeas_int (ae_of_all _ hpt)).norm)
            hdom_int.integrableOn (ae_of_all _ hpt)
      _ ≤ ∫ y : Space n,
            (2 : ℝ) ^ ((n : ℝ) + s) * ‖x‖ ^ (-((n : ℝ) + s)) * ((|φ (x + y)| + |φ (x - y)|) / 2) :=
          setIntegral_le_integral hdom_int (ae_of_all _ fun y => by positivity)
      _ = (2 : ℝ) ^ ((n : ℝ) + s) * (∫ z : Space n, |φ z|) * ‖x‖ ^ (-((n : ℝ) + s)) := hdom_eval

-- Symmetry pairing: ∫ L_eps ε * (-Δ)^(s/2) φ = ∫ φ * K_kernel ε
lemma pairing_L_eps_eq_K {n : ℕ} {s ε : ℝ} (hn : 1 ≤ n) (hs0 : 0 < s) (hs2 : s < 2)
    (hε : 0 < ε) {φ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    (∫ x : Space n, L_eps ε x * OMA.S_mo_397681.fractionalLaplacian n s φ x) =
      ∫ x : Space n, φ x * K_kernel n s ε x := by
  have : Nontrivial (Space n) := nontrivial_space hn
  obtain ⟨R₀, C₁, C₂, hR₀1, hC₁, hC₂, hR₀_sub, hT_unif, hT_tail⟩ :=
    T_trunc_phi_bounds hn hs0 hs2 hφ hsupp
  obtain ⟨M₀, hM₀⟩ := hsupp.exists_bound_of_continuous hφ.continuous
  have hφ_int : Integrable (fun z : Space n => |φ z|) volume :=
    (hφ.continuous.integrable_of_hasCompactSupport hsupp).norm
  have hL_cont : Continuous (L_eps (n := n) ε) := by
    unfold L_eps
    exact continuous_const.mul ((continuous_norm.pow 2 |>.add continuous_const).log fun x =>
      (show (0 : ℝ) < ‖x‖ ^ 2 + ε ^ 2 by positivity).ne')
  -- Step 1: Symmetry of T_trunc n s δ for every δ > 0
  have hsym_delta : ∀ δ : ℝ, 0 < δ →
      (∫ x : Space n, L_eps ε x * T_trunc n s δ φ x) =
        ∫ x : Space n, φ x * T_trunc n s δ (L_eps ε) x := by
    intro δ hδ
    unfold T_trunc
    simp_rw [← mul_assoc, mul_comm (L_eps ε _), mul_comm (φ _), mul_assoc, integral_const_mul]
    congr 1
    simp_rw [← integral_const_mul]
    -- Joint integrability of LHS: (x, y) ↦ L_eps ε x * (φ x - (φ(x+y) + φ(x-y))/2) / ‖y‖^(n+s)
    let F1 : Space n → Space n → ℝ := fun x y =>
      L_eps ε x * ((φ x - (φ (x + y) + φ (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s))
    let F2 : Space n → Space n → ℝ := fun x y =>
      φ x * ((L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s))
    set Bε : ℝ := |Real.log ε| + Real.log (1 + ε) + Real.log (1 + R₀)
    have hBε : 0 ≤ Bε := by
      dsimp only [Bε]
      have h1 : 0 ≤ Real.log (1 + ε) := Real.log_nonneg (by linarith)
      have h2 : 0 ≤ Real.log (1 + R₀) := Real.log_nonneg (by linarith)
      linarith [abs_nonneg (Real.log ε)]
    have hL_on_supp : ∀ z : Space n, z ∈ Metric.ball (0 : Space n) R₀ → |L_eps ε z| ≤ Bε := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hb := L_eps_abs_bound hε z
      have hl : Real.log (1 + ‖z‖) ≤ Real.log (1 + R₀) := Real.log_le_log (by positivity) (by linarith)
      dsimp only [Bε]; linarith
    have hL_shift : ∀ x y : Space n, x + y ∈ Metric.ball (0 : Space n) R₀ →
        |L_eps ε x| ≤ Bε + Real.log (1 + ‖y‖) := by
      intro x y hxy
      rw [Metric.mem_ball, dist_zero_right] at hxy
      have hb := L_eps_abs_bound hε x
      have htri : 1 + ‖x‖ ≤ (1 + R₀) * (1 + ‖y‖) := by
        have h' : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by simpa [add_sub_cancel_right] using norm_sub_le (x + y) y
        nlinarith [norm_nonneg y]
      have hl : Real.log (1 + ‖x‖) ≤ Real.log (1 + R₀) + Real.log (1 + ‖y‖) := by
        calc
          Real.log (1 + ‖x‖) ≤ Real.log ((1 + R₀) * (1 + ‖y‖)) := Real.log_le_log (by positivity) htri
          _ = Real.log (1 + R₀) + Real.log (1 + ‖y‖) := Real.log_mul (by positivity) (by positivity)
      dsimp only [Bε]; linarith
    have hF1_prod : Integrable (Function.uncurry F1)
        (volume.prod (volume.restrict (Metric.ball (0 : Space n) δ)ᶜ)) := by
      rw [integrable_prod_iff']
      · constructor
        · filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
          simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
          have hyn : 0 < ‖y‖ := lt_of_lt_of_le hδ hy
          have hdom : Integrable (fun x : Space n =>
              (Bε + Real.log (1 + ‖y‖)) / ‖y‖ ^ ((n : ℝ) + s) *
                (|φ x| + (|φ (x + y)| + |φ (x - y)|) / 2)) volume :=
            ((hφ_int.add (((hφ_int.comp_add_right y).add (hφ_int.comp_sub_right y)).div_const 2))).const_mul _
          refine hdom.mono' ?_ ?_
          · have hmeas : Measurable (fun x : Space n => Function.uncurry F1 (x, y)) := by
              dsimp only [Function.uncurry, F1]
              exact hL_cont.measurable.mul (((hφ.continuous.measurable.sub
                (((hφ.continuous.comp (continuous_id.add continuous_const)).add
                  (hφ.continuous.comp (continuous_id.sub continuous_const))).div_const 2).measurable)).div_const _)
            exact hmeas.aestronglyMeasurable
          · filter_upwards with x
            dsimp only [Function.uncurry, F1]
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hyn _)]
            have h0 : |L_eps ε x * φ x| ≤ (Bε + Real.log (1 + ‖y‖)) * |φ x| := by
              by_cases hφ0 : φ x = 0
              · simp [hφ0]
              · rw [abs_mul]
                have := hL_on_supp x (hR₀_sub (subset_tsupport φ hφ0))
                have hl : 0 ≤ Real.log (1 + ‖y‖) := Real.log_nonneg (by linarith)
                exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            have h1 : |L_eps ε x * φ (x + y)| ≤ (Bε + Real.log (1 + ‖y‖)) * |φ (x + y)| := by
              by_cases hφ0 : φ (x + y) = 0
              · simp [hφ0]
              · rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (hL_shift x y (hR₀_sub (subset_tsupport φ hφ0))) (abs_nonneg _)
            have h2 : |L_eps ε x * φ (x - y)| ≤ (Bε + Real.log (1 + ‖y‖)) * |φ (x - y)| := by
              by_cases hφ0 : φ (x - y) = 0
              · simp [hφ0]
              · rw [abs_mul]
                have hxy : x + (-y) ∈ Metric.ball (0 : Space n) R₀ := by
                  simpa [sub_eq_add_neg] using hR₀_sub (subset_tsupport φ hφ0)
                have hs := hL_shift x (-y) hxy
                rw [norm_neg] at hs
                exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
            have hnum : |L_eps ε x| * |φ x - (φ (x + y) + φ (x - y)) / 2| ≤
                (Bε + Real.log (1 + ‖y‖)) * (|φ x| + (|φ (x + y)| + |φ (x - y)|) / 2) := by
              have htri : |L_eps ε x * (φ x - (φ (x + y) + φ (x - y)) / 2)| ≤
                  |L_eps ε x * φ x| + (|L_eps ε x * φ (x + y)| + |L_eps ε x * φ (x - y)|) / 2 := by
                have heq : L_eps ε x * (φ x - (φ (x + y) + φ (x - y)) / 2) =
                    L_eps ε x * φ x - (L_eps ε x * φ (x + y) + L_eps ε x * φ (x - y)) / 2 := by ring
                rw [heq]
                calc
                  _ ≤ |L_eps ε x * φ x| + |(L_eps ε x * φ (x + y) + L_eps ε x * φ (x - y)) / 2| := abs_sub _ _
                  _ = |L_eps ε x * φ x| + |L_eps ε x * φ (x + y) + L_eps ε x * φ (x - y)| / 2 := by
                      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                  _ ≤ |L_eps ε x * φ x| + (|L_eps ε x * φ (x + y)| + |L_eps ε x * φ (x - y)|) / 2 := by
                      linarith [abs_add_le (L_eps ε x * φ (x + y)) (L_eps ε x * φ (x - y))]
              rw [← abs_mul]
              linarith
            calc
              |L_eps ε x| * (|φ x - (φ (x + y) + φ (x - y)) / 2| / ‖y‖ ^ ((n : ℝ) + s))
                = (|L_eps ε x| * |φ x - (φ (x + y) + φ (x - y)) / 2|) / ‖y‖ ^ ((n : ℝ) + s) := by ring
              _ ≤ ((Bε + Real.log (1 + ‖y‖)) * (|φ x| + (|φ (x + y)| + |φ (x - y)|) / 2)) / ‖y‖ ^ ((n : ℝ) + s) :=
                div_le_div_of_nonneg_right hnum (by positivity)
              _ = _ := by ring
        · -- Outer y-integrability on (ball 0 δ)ᶜ
          set Iφ : ℝ := ∫ z : Space n, |φ z|
          have h1 := (integrableOn_compl_ball_norm_rpow (n := n) (α := (n : ℝ) + s) (by linarith) hδ).const_mul (2 * Bε * Iφ)
          have h2 := (integrableOn_compl_ball_log_mul_norm_rpow (n := n) (α := (n : ℝ) + s) (by linarith) hδ).const_mul (2 * Iφ)
          refine (h1.add h2).mono' (AEStronglyMeasurable.integral_prod_right'
            (f := Function.uncurry fun y x => ‖F1 x y‖) (by
              have hmeas : Measurable (Function.uncurry fun y x => ‖F1 x y‖) := by
                unfold Function.uncurry F1
                have h1' : Measurable (fun p : Space n × Space n => L_eps ε p.2) :=
                  hL_cont.measurable.comp measurable_snd
                have h2' : Measurable (fun p : Space n × Space n => φ p.2) :=
                  hφ.continuous.measurable.comp measurable_snd
                have h3' : Measurable (fun p : Space n × Space n => φ (p.2 + p.1)) :=
                  hφ.continuous.measurable.comp (measurable_snd.add measurable_fst)
                have h4' : Measurable (fun p : Space n × Space n => φ (p.2 - p.1)) :=
                  hφ.continuous.measurable.comp (measurable_snd.sub measurable_fst)
                exact (h1'.mul ((h2'.sub ((h3'.add h4').div_const 2)).div (by fun_prop))).norm
              exact hmeas.aestronglyMeasurable)) ?_
          filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
          simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
          have hyn : 0 < ‖y‖ := lt_of_lt_of_le hδ hy
          dsimp only [Function.uncurry]
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          have hdom : Integrable (fun x : Space n =>
              (Bε + Real.log (1 + ‖y‖)) / ‖y‖ ^ ((n : ℝ) + s) *
                (|φ x| + (|φ (x + y)| + |φ (x - y)|) / 2)) volume :=
            ((hφ_int.add (((hφ_int.comp_add_right y).add (hφ_int.comp_sub_right y)).div_const 2))).const_mul _
          have hpt : ∀ x : Space n, ‖F1 x y‖ ≤
              (Bε + Real.log (1 + ‖y‖)) / ‖y‖ ^ ((n : ℝ) + s) *
                (|φ x| + (|φ (x + y)| + |φ (x - y)|) / 2) := by
            intro x
            dsimp only [F1]
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hyn _)]
            have h0 : |L_eps ε x * φ x| ≤ (Bε + Real.log (1 + ‖y‖)) * |φ x| := by
              by_cases hφ0 : φ x = 0
              · simp [hφ0]
              · rw [abs_mul]
                have := hL_on_supp x (hR₀_sub (subset_tsupport φ hφ0))
                have hl : 0 ≤ Real.log (1 + ‖y‖) := Real.log_nonneg (by linarith)
                exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            have h1' : |L_eps ε x * φ (x + y)| ≤ (Bε + Real.log (1 + ‖y‖)) * |φ (x + y)| := by
              by_cases hφ0 : φ (x + y) = 0
              · simp [hφ0]
              · rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (hL_shift x y (hR₀_sub (subset_tsupport φ hφ0))) (abs_nonneg _)
            have h2' : |L_eps ε x * φ (x - y)| ≤ (Bε + Real.log (1 + ‖y‖)) * |φ (x - y)| := by
              by_cases hφ0 : φ (x - y) = 0
              · simp [hφ0]
              · rw [abs_mul]
                have hxy : x + (-y) ∈ Metric.ball (0 : Space n) R₀ := by
                  simpa [sub_eq_add_neg] using hR₀_sub (subset_tsupport φ hφ0)
                have hs := hL_shift x (-y) hxy
                rw [norm_neg] at hs
                exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
            have hnum : |L_eps ε x| * |φ x - (φ (x + y) + φ (x - y)) / 2| ≤
                (Bε + Real.log (1 + ‖y‖)) * (|φ x| + (|φ (x + y)| + |φ (x - y)|) / 2) := by
              have htri : |L_eps ε x * (φ x - (φ (x + y) + φ (x - y)) / 2)| ≤
                  |L_eps ε x * φ x| + (|L_eps ε x * φ (x + y)| + |L_eps ε x * φ (x - y)|) / 2 := by
                have heq : L_eps ε x * (φ x - (φ (x + y) + φ (x - y)) / 2) =
                    L_eps ε x * φ x - (L_eps ε x * φ (x + y) + L_eps ε x * φ (x - y)) / 2 := by ring
                rw [heq]
                calc
                  _ ≤ |L_eps ε x * φ x| + |(L_eps ε x * φ (x + y) + L_eps ε x * φ (x - y)) / 2| := abs_sub _ _
                  _ = |L_eps ε x * φ x| + |L_eps ε x * φ (x + y) + L_eps ε x * φ (x - y)| / 2 := by
                      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                  _ ≤ |L_eps ε x * φ x| + (|L_eps ε x * φ (x + y)| + |L_eps ε x * φ (x - y)|) / 2 := by
                      linarith [abs_add_le (L_eps ε x * φ (x + y)) (L_eps ε x * φ (x - y))]
              rw [← abs_mul]
              linarith
            calc
              |L_eps ε x| * (|φ x - (φ (x + y) + φ (x - y)) / 2| / ‖y‖ ^ ((n : ℝ) + s))
                = (|L_eps ε x| * |φ x - (φ (x + y) + φ (x - y)) / 2|) / ‖y‖ ^ ((n : ℝ) + s) := by ring
              _ ≤ ((Bε + Real.log (1 + ‖y‖)) * (|φ x| + (|φ (x + y)| + |φ (x - y)|) / 2)) / ‖y‖ ^ ((n : ℝ) + s) :=
                div_le_div_of_nonneg_right hnum (by positivity)
              _ = _ := by ring
          have hintF1 : Integrable (fun x : Space n => ‖F1 x y‖) volume :=
            (hdom.mono' (by
              have hmeas : Measurable (fun x : Space n => F1 x y) := by
                dsimp only [F1]
                exact hL_cont.measurable.mul (((hφ.continuous.measurable.sub
                  (((hφ.continuous.comp (continuous_id.add continuous_const)).add
                    (hφ.continuous.comp (continuous_id.sub continuous_const))).div_const 2).measurable)).div_const _)
              exact hmeas.aestronglyMeasurable) (ae_of_all _ hpt)).norm
          have hle := integral_mono hintF1 hdom hpt
          have hpm_int : Integrable (fun x : Space n => (|φ (x + y)| + |φ (x - y)|) / 2) volume :=
            ((hφ_int.comp_add_right y).add (hφ_int.comp_sub_right y)).div_const 2
          rw [integral_const_mul, integral_add hφ_int hpm_int,
            integral_div, integral_add (hφ_int.comp_add_right y) (hφ_int.comp_sub_right y),
            MeasureTheory.integral_add_right_eq_self (fun z : Space n => |φ z|) y,
            MeasureTheory.integral_sub_right_eq_self (fun z : Space n => |φ z|) y] at hle
          calc
            (∫ x : Space n, ‖F1 x y‖)
              ≤ (Bε + Real.log (1 + ‖y‖)) / ‖y‖ ^ ((n : ℝ) + s) * (Iφ + (Iφ + Iφ) / 2) := hle
            _ = (2 * Bε * Iφ) * ‖y‖ ^ (-((n : ℝ) + s)) +
                  (2 * Iφ) * (Real.log (1 + ‖y‖) * ‖y‖ ^ (-((n : ℝ) + s))) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg hyn.le]; ring
      · have hmeas : Measurable (Function.uncurry F1) := by
          unfold Function.uncurry F1
          have h1' : Measurable (fun p : Space n × Space n => L_eps ε p.1) :=
            hL_cont.measurable.comp measurable_fst
          have h2' : Measurable (fun p : Space n × Space n => φ p.1) :=
            hφ.continuous.measurable.comp measurable_fst
          have h3' : Measurable (fun p : Space n × Space n => φ (p.1 + p.2)) :=
            hφ.continuous.measurable.comp (measurable_fst.add measurable_snd)
          have h4' : Measurable (fun p : Space n × Space n => φ (p.1 - p.2)) :=
            hφ.continuous.measurable.comp (measurable_fst.sub measurable_snd)
          exact h1'.mul ((h2'.sub ((h3'.add h4').div_const 2)).div (by fun_prop))
        exact hmeas.aestronglyMeasurable
    -- Joint integrability of RHS: F2
    have hF2_prod : Integrable (Function.uncurry F2)
        (volume.prod (volume.restrict (Metric.ball (0 : Space n) δ)ᶜ)) := by
      have h1 := (integrableOn_compl_ball_norm_rpow (n := n) (α := (n : ℝ) + s) (by linarith) hδ).const_mul (2 * Bε)
      have h2 := (integrableOn_compl_ball_log_mul_norm_rpow (n := n) (α := (n : ℝ) + s) (by linarith) hδ).const_mul 1
      have hdom_prod : Integrable (Function.uncurry fun x y : Space n =>
          |φ x| * ((2 * Bε) * ‖y‖ ^ (-((n : ℝ) + s)) + 1 * (Real.log (1 + ‖y‖) * ‖y‖ ^ (-((n : ℝ) + s)))))
          (volume.prod (volume.restrict (Metric.ball (0 : Space n) δ)ᶜ)) :=
        hφ_int.mul_prod (h1.add h2)
      refine hdom_prod.mono' ?_ ?_
      · have hmeas : Measurable (Function.uncurry F2) := by
          unfold Function.uncurry F2
          have h1' : Measurable (fun p : Space n × Space n => φ p.1) :=
            hφ.continuous.measurable.comp measurable_fst
          have h2' : Measurable (fun p : Space n × Space n => L_eps ε p.1) :=
            hL_cont.measurable.comp measurable_fst
          have h3' : Measurable (fun p : Space n × Space n => L_eps ε (p.1 + p.2)) :=
            hL_cont.measurable.comp (measurable_fst.add measurable_snd)
          have h4' : Measurable (fun p : Space n × Space n => L_eps ε (p.1 - p.2)) :=
            hL_cont.measurable.comp (measurable_fst.sub measurable_snd)
          exact h1'.mul ((h2'.sub ((h3'.add h4').div_const 2)).div (by fun_prop))
        exact hmeas.aestronglyMeasurable
      · rw [Measure.ae_prod_iff_ae_ae (by
          have hmeas : Measurable (Function.uncurry F2) := by
            unfold Function.uncurry F2
            have h1' : Measurable (fun p : Space n × Space n => φ p.1) :=
              hφ.continuous.measurable.comp measurable_fst
            have h2' : Measurable (fun p : Space n × Space n => L_eps ε p.1) :=
              hL_cont.measurable.comp measurable_fst
            have h3' : Measurable (fun p : Space n × Space n => L_eps ε (p.1 + p.2)) :=
              hL_cont.measurable.comp (measurable_fst.add measurable_snd)
            have h4' : Measurable (fun p : Space n × Space n => L_eps ε (p.1 - p.2)) :=
              hL_cont.measurable.comp (measurable_fst.sub measurable_snd)
            exact h1'.mul ((h2'.sub ((h3'.add h4').div_const 2)).div (by fun_prop))
          have hmeas2 : Measurable (Function.uncurry fun x y : Space n =>
              |φ x| * ((2 * Bε) * ‖y‖ ^ (-((n : ℝ) + s)) + 1 * (Real.log (1 + ‖y‖) * ‖y‖ ^ (-((n : ℝ) + s))))) := by
            unfold Function.uncurry
            exact (hφ.continuous.measurable.comp measurable_fst).abs.mul (by fun_prop)
          exact measurableSet_le hmeas.norm hmeas2)]
        filter_upwards with x
        filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
        simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
        have hyn : 0 < ‖y‖ := lt_of_lt_of_le hδ hy
        dsimp only [Function.uncurry, F2]
        by_cases hφ0 : φ x = 0
        · simp [hφ0]
        · have hxR : x ∈ Metric.ball (0 : Space n) R₀ := hR₀_sub (subset_tsupport φ hφ0)
          have hx_lt : ‖x‖ < R₀ := by rwa [Metric.mem_ball, dist_zero_right] at hxR
          have hLx := hL_on_supp x hxR
          have hLpm : ∀ z : Space n, ‖z‖ ≤ R₀ + ‖y‖ → |L_eps ε z| ≤ Bε + Real.log (1 + ‖y‖) := by
            intro z hz
            have hb := L_eps_abs_bound hε z
            have htri : 1 + ‖z‖ ≤ (1 + R₀) * (1 + ‖y‖) := by nlinarith [norm_nonneg y]
            have hl : Real.log (1 + ‖z‖) ≤ Real.log (1 + R₀) + Real.log (1 + ‖y‖) := by
              calc
                Real.log (1 + ‖z‖) ≤ Real.log ((1 + R₀) * (1 + ‖y‖)) := Real.log_le_log (by positivity) htri
                _ = Real.log (1 + R₀) + Real.log (1 + ‖y‖) := Real.log_mul (by positivity) (by positivity)
            dsimp only [Bε]; linarith
          have hLp : |L_eps ε (x + y)| ≤ Bε + Real.log (1 + ‖y‖) :=
            hLpm (x + y) (by linarith [norm_add_le x y])
          have hLm : |L_eps ε (x - y)| ≤ Bε + Real.log (1 + ‖y‖) :=
            hLpm (x - y) (by linarith [norm_sub_le x y])
          have hdiff : |L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2| ≤ 2 * Bε + Real.log (1 + ‖y‖) := by
            calc
              _ ≤ |L_eps ε x| + |(L_eps ε (x + y) + L_eps ε (x - y)) / 2| := abs_sub _ _
              _ = |L_eps ε x| + |L_eps ε (x + y) + L_eps ε (x - y)| / 2 := by
                  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              _ ≤ |L_eps ε x| + (|L_eps ε (x + y)| + |L_eps ε (x - y)|) / 2 := by
                  linarith [abs_add_le (L_eps ε (x + y)) (L_eps ε (x - y))]
              _ ≤ 2 * Bε + Real.log (1 + ‖y‖) := by linarith
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hyn _)]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          calc
            _ ≤ (2 * Bε + Real.log (1 + ‖y‖)) / ‖y‖ ^ ((n : ℝ) + s) :=
              div_le_div_of_nonneg_right hdiff (by positivity)
            _ = (2 * Bε) * ‖y‖ ^ (-((n : ℝ) + s)) + 1 * (Real.log (1 + ‖y‖) * ‖y‖ ^ (-((n : ℝ) + s))) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg hyn.le]; ring
    change (∫ x : Space n, ∫ y in (Metric.ball (0 : Space n) δ)ᶜ, F1 x y) =
      ∫ x : Space n, ∫ y in (Metric.ball (0 : Space n) δ)ᶜ, F2 x y
    rw [MeasureTheory.integral_integral_swap hF1_prod, MeasureTheory.integral_integral_swap hF2_prod]
    refine setIntegral_congr_fun measurableSet_ball.compl fun y _ => ?_
    -- For each fixed y, ∫ x, F1 x y = ∫ x, F2 x y by translation invariance
    have hsplit1 : (fun x : Space n => F1 x y) = fun x =>
        (‖y‖ ^ ((n : ℝ) + s))⁻¹ * (L_eps ε x * φ x - (1 / 2 : ℝ) * (L_eps ε x * φ (x + y) + L_eps ε x * φ (x - y))) := by
      funext x; dsimp only [F1]; ring
    have hsplit2 : (fun x : Space n => F2 x y) = fun x =>
        (‖y‖ ^ ((n : ℝ) + s))⁻¹ * (φ x * L_eps ε x - (1 / 2 : ℝ) * (φ x * L_eps ε (x + y) + φ x * L_eps ε (x - y))) := by
      funext x; dsimp only [F2]; ring
    rw [hsplit1, hsplit2, integral_const_mul, integral_const_mul]
    congr 1
    have hI0 : Integrable (fun x : Space n => L_eps ε x * φ x) volume :=
      (hL_cont.mul hφ.continuous).integrable_of_hasCompactSupport (hsupp.mul_left)
    have hI1 : Integrable (fun x : Space n => L_eps ε x * φ (x + y)) volume := by
      have hsupp_shift : HasCompactSupport (fun x : Space n => φ (x + y)) :=
        hsupp.comp_homeomorph (Homeomorph.addRight y)
      exact (hL_cont.mul (hφ.continuous.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
        hsupp_shift.mul_left
    have hI2 : Integrable (fun x : Space n => L_eps ε x * φ (x - y)) volume := by
      have hsupp_shift : HasCompactSupport (fun x : Space n => φ (x - y)) :=
        hsupp.comp_homeomorph (Homeomorph.subRight y)
      exact (hL_cont.mul (hφ.continuous.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
        hsupp_shift.mul_left
    have hJ1 : Integrable (fun x : Space n => φ x * L_eps ε (x + y)) volume :=
      (hφ.continuous.mul (hL_cont.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
        hsupp.mul_right
    have hJ2 : Integrable (fun x : Space n => φ x * L_eps ε (x - y)) volume :=
      (hφ.continuous.mul (hL_cont.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
        hsupp.mul_right
    have hJ0 : Integrable (fun x : Space n => φ x * L_eps ε x) volume :=
      (hφ.continuous.mul hL_cont).integrable_of_hasCompactSupport hsupp.mul_right
    have ht1 : (∫ x : Space n, L_eps ε x * φ (x + y)) = ∫ x : Space n, φ x * L_eps ε (x - y) := by
      rw [← MeasureTheory.integral_sub_right_eq_self (fun x : Space n => L_eps ε x * φ (x + y)) y]
      congr 1; funext x; simp [sub_add_cancel, mul_comm]
    have ht2 : (∫ x : Space n, L_eps ε x * φ (x - y)) = ∫ x : Space n, φ x * L_eps ε (x + y) := by
      rw [← MeasureTheory.integral_add_right_eq_self (fun x : Space n => L_eps ε x * φ (x - y)) y]
      congr 1; funext x; simp [add_sub_cancel_right, mul_comm]
    have h0eq : (∫ x : Space n, L_eps ε x * φ x) = ∫ x : Space n, φ x * L_eps ε x := by
      congr 1; funext x; ring
    have hI12 : Integrable (fun x : Space n => (1 / 2 : ℝ) * (L_eps ε x * φ (x + y) + L_eps ε x * φ (x - y))) volume :=
      (hI1.add hI2).const_mul (1 / 2 : ℝ)
    have hJ12 : Integrable (fun x : Space n => (1 / 2 : ℝ) * (φ x * L_eps ε (x + y) + φ x * L_eps ε (x - y))) volume :=
      (hJ1.add hJ2).const_mul (1 / 2 : ℝ)
    rw [integral_sub hI0 hI12, integral_const_mul (1 / 2 : ℝ), integral_add hI1 hI2,
      integral_sub hJ0 hJ12, integral_const_mul (1 / 2 : ℝ), integral_add hJ1 hJ2,
      h0eq, ht1, ht2]
    ring
  -- Step 2: Take δ → 0+ on LHS and RHS by DCT
  have hlim_lhs : Tendsto (fun δ : ℝ => ∫ x : Space n, L_eps ε x * T_trunc n s δ φ x)
      (𝓝[>] 0) (𝓝 (∫ x : Space n, L_eps ε x * OMA.S_mo_397681.fractionalLaplacian n s φ x)) := by
    let g_lhs : Space n → ℝ := fun x =>
      (Metric.ball (0 : Space n) (2 * R₀)).indicator
        (fun z => C₁ * (|Real.log ε| + Real.log (1 + ε) + Real.log (1 + 2 * R₀))) x +
      (Metric.ball (0 : Space n) (2 * R₀))ᶜ.indicator
        (fun z => C₂ * ((|Real.log ε| + Real.log (1 + ε)) * ‖z‖ ^ (-((n : ℝ) + s)) +
          Real.log (1 + ‖z‖) * ‖z‖ ^ (-((n : ℝ) + s)))) x
    have hg_lhs : Integrable g_lhs volume := by
      have h1 : IntegrableOn (fun _ : Space n => C₁ * (|Real.log ε| + Real.log (1 + ε) + Real.log (1 + 2 * R₀)))
          (Metric.ball (0 : Space n) (2 * R₀)) := integrableOn_const (hs := measure_ball_lt_top.ne)
      have h2a := (integrableOn_compl_ball_norm_rpow (n := n) (α := (n : ℝ) + s) (by linarith) (by positivity : 0 < 2 * R₀)).const_mul
        (|Real.log ε| + Real.log (1 + ε))
      have h2b := integrableOn_compl_ball_log_mul_norm_rpow (n := n) (α := (n : ℝ) + s) (by linarith) (by positivity : 0 < 2 * R₀)
      have h2 : IntegrableOn (fun z : Space n => C₂ * ((|Real.log ε| + Real.log (1 + ε)) * ‖z‖ ^ (-((n : ℝ) + s)) +
          Real.log (1 + ‖z‖) * ‖z‖ ^ (-((n : ℝ) + s)))) (Metric.ball (0 : Space n) (2 * R₀))ᶜ :=
        (h2a.add h2b).const_mul C₂
      exact (IntegrableOn.integrable_indicator h1 measurableSet_ball).add
        (IntegrableOn.integrable_indicator h2 measurableSet_ball.compl)
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence g_lhs ?_ ?_ hg_lhs ?_
    · filter_upwards [self_mem_nhdsWithin] with δ _
      have hmeas_T : AEStronglyMeasurable (T_trunc n s δ φ) volume := by
        unfold T_trunc
        refine AEStronglyMeasurable.const_mul ?_ _
        refine AEStronglyMeasurable.integral_prod_right' (ν := volume.restrict (Metric.ball (0 : Space n) δ)ᶜ)
          (f := Function.uncurry fun x y : Space n => (φ x - (φ (x + y) + φ (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)) ?_
        have hmeas : Measurable (Function.uncurry fun x y : Space n =>
            (φ x - (φ (x + y) + φ (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)) := by
          unfold Function.uncurry
          have h1' : Measurable (fun p : Space n × Space n => φ p.1) := hφ.continuous.measurable.comp measurable_fst
          have h2' : Measurable (fun p : Space n × Space n => φ (p.1 + p.2)) :=
            hφ.continuous.measurable.comp (measurable_fst.add measurable_snd)
          have h3' : Measurable (fun p : Space n × Space n => φ (p.1 - p.2)) :=
            hφ.continuous.measurable.comp (measurable_fst.sub measurable_snd)
          exact (h1'.sub ((h2'.add h3').div_const 2)).div (by fun_prop)
        exact hmeas.aestronglyMeasurable
      exact hL_cont.aestronglyMeasurable.mul hmeas_T
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      have hLe := L_eps_abs_bound hε x
      have hlε : 0 ≤ Real.log (1 + ε) := Real.log_nonneg (by linarith)
      have hlR : 0 ≤ Real.log (1 + 2 * R₀) := Real.log_nonneg (by linarith)
      by_cases hx : ‖x‖ < 2 * R₀
      · have hmem : x ∈ Metric.ball (0 : Space n) (2 * R₀) := by rwa [Metric.mem_ball, dist_zero_right]
        have hlx : Real.log (1 + ‖x‖) ≤ Real.log (1 + 2 * R₀) := Real.log_le_log (by positivity) (by linarith)
        have hLbd : |L_eps ε x| ≤ |Real.log ε| + Real.log (1 + ε) + Real.log (1 + 2 * R₀) := by linarith
        have hTbd := hT_unif δ x hδ.le
        dsimp only [g_lhs]
        rw [indicator_of_mem hmem]
        have h1 : |L_eps ε x| * |T_trunc n s δ φ x| ≤
            C₁ * (|Real.log ε| + Real.log (1 + ε) + Real.log (1 + 2 * R₀)) := by
          calc
            |L_eps ε x| * |T_trunc n s δ φ x|
              ≤ (|Real.log ε| + Real.log (1 + ε) + Real.log (1 + 2 * R₀)) * C₁ :=
                mul_le_mul hLbd hTbd (abs_nonneg _) (by linarith [abs_nonneg (Real.log ε)])
            _ = _ := by ring
        have h2nn : 0 ≤ (Metric.ball (0 : Space n) (2 * R₀))ᶜ.indicator
            (fun z => C₂ * ((|Real.log ε| + Real.log (1 + ε)) * ‖z‖ ^ (-((n : ℝ) + s)) +
              Real.log (1 + ‖z‖) * ‖z‖ ^ (-((n : ℝ) + s)))) x :=
          indicator_nonneg (fun z _ => by
            have hlogz : 0 ≤ Real.log (1 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
            positivity) x
        linarith
      · push Not at hx
        have hmemc : x ∈ (Metric.ball (0 : Space n) (2 * R₀))ᶜ := by
          rw [mem_compl_iff, Metric.mem_ball, dist_zero_right]; linarith
        have hTbd := hT_tail δ x hδ.le hx
        dsimp only [g_lhs]
        rw [indicator_of_mem hmemc]
        have h1 : |L_eps ε x| * |T_trunc n s δ φ x| ≤
            C₂ * ((|Real.log ε| + Real.log (1 + ε)) * ‖x‖ ^ (-((n : ℝ) + s)) +
              Real.log (1 + ‖x‖) * ‖x‖ ^ (-((n : ℝ) + s))) := by
          have hlogx : 0 ≤ Real.log (1 + ‖x‖) := Real.log_nonneg (by linarith [norm_nonneg x])
          calc
            |L_eps ε x| * |T_trunc n s δ φ x|
              ≤ (|Real.log ε| + Real.log (1 + ε) + Real.log (1 + ‖x‖)) * (C₂ * ‖x‖ ^ (-((n : ℝ) + s))) :=
                mul_le_mul hLe hTbd (abs_nonneg _) (by linarith [abs_nonneg (Real.log ε)])
            _ = _ := by ring
        have h1nn : 0 ≤ (Metric.ball (0 : Space n) (2 * R₀)).indicator
            (fun _ => C₁ * (|Real.log ε| + Real.log (1 + ε) + Real.log (1 + 2 * R₀))) x :=
          indicator_nonneg (fun _ _ => mul_nonneg hC₁ (by linarith [abs_nonneg (Real.log ε)])) x
        linarith
    · -- Pointwise convergence T_trunc n s δ φ x → fractionalLaplacian n s φ x as δ → 0+
      filter_upwards with x
      apply Tendsto.const_mul
      unfold T_trunc OMA.S_mo_397681.fractionalLaplacian
      apply Tendsto.const_mul
      have hφ_y_int : Integrable (fun y : Space n => (φ x - (φ (x + y) + φ (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)) volume := by
        obtain ⟨M₂, hM₂, h2nd⟩ := phi_second_diff_bound hφ hsupp
        let g_y : Space n → ℝ := fun y =>
          (Metric.ball (0 : Space n) 1).indicator (fun w => M₂ * ‖w‖ ^ (-((n : ℝ) + s - 2))) y +
          (Metric.ball (0 : Space n) 1)ᶜ.indicator (fun w => (2 * max M₀ 0) * ‖w‖ ^ (-((n : ℝ) + s))) y
        have hgy : Integrable g_y volume :=
          (IntegrableOn.integrable_indicator
            ((integrableOn_ball_norm_rpow hn (α := (n : ℝ) + s - 2) (by linarith) zero_lt_one).const_mul M₂)
            measurableSet_ball).add
          (IntegrableOn.integrable_indicator
            ((integrableOn_compl_ball_norm_rpow (n := n) (α := (n : ℝ) + s) (by linarith) zero_lt_one).const_mul (2 * max M₀ 0))
            measurableSet_ball.compl)
        refine hgy.mono' ?_ ?_
        · have hmeas : Measurable (fun y : Space n => (φ x - (φ (x + y) + φ (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)) :=
            (continuous_const.sub (((hφ.continuous.comp (continuous_const.add continuous_id)).add
              (hφ.continuous.comp (continuous_const.sub continuous_id))).div_const 2)).measurable.div
              (by fun_prop)
          exact hmeas.aestronglyMeasurable
        · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Space n))] with y hy0
          have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hyn _)]
          by_cases hy1 : ‖y‖ < 1
          · have hmem : y ∈ Metric.ball (0 : Space n) 1 := by rwa [Metric.mem_ball, dist_zero_right]
            have hpow : ‖y‖ ^ 2 / ‖y‖ ^ ((n : ℝ) + s) = ‖y‖ ^ (-((n : ℝ) + s - 2)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg hyn.le, ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_add hyn]
              congr 1; push_cast; ring
            dsimp only [g_y]; rw [indicator_of_mem hmem]
            have h1' : |φ x - (φ (x + y) + φ (x - y)) / 2| / ‖y‖ ^ ((n : ℝ) + s) ≤ M₂ * ‖y‖ ^ (-((n : ℝ) + s - 2)) := by
              calc
                _ ≤ (M₂ * ‖y‖ ^ 2) / ‖y‖ ^ ((n : ℝ) + s) := div_le_div_of_nonneg_right (h2nd x y) (by positivity)
                _ = M₂ * (‖y‖ ^ 2 / ‖y‖ ^ ((n : ℝ) + s)) := by ring
                _ = _ := by rw [hpow]
            linarith [indicator_nonneg (s := (Metric.ball (0 : Space n) 1)ᶜ)
              (f := fun w => (2 * max M₀ 0) * ‖w‖ ^ (-((n : ℝ) + s))) (fun _ _ => by positivity) y]
          · push Not at hy1
            have hmemc : y ∈ (Metric.ball (0 : Space n) 1)ᶜ := by rw [mem_compl_iff, Metric.mem_ball, dist_zero_right]; linarith
            have hbd : |φ x - (φ (x + y) + φ (x - y)) / 2| ≤ 2 * max M₀ 0 := by
              have h0 : |φ x| ≤ max M₀ 0 := (by simpa [Real.norm_eq_abs] using hM₀ x : |φ x| ≤ M₀).trans (le_max_left M₀ 0)
              have h1 : |φ (x + y)| ≤ max M₀ 0 := (by simpa [Real.norm_eq_abs] using hM₀ (x + y) : |φ (x + y)| ≤ M₀).trans (le_max_left M₀ 0)
              have h2 : |φ (x - y)| ≤ max M₀ 0 := (by simpa [Real.norm_eq_abs] using hM₀ (x - y) : |φ (x - y)| ≤ M₀).trans (le_max_left M₀ 0)
              calc
                _ ≤ |φ x| + |(φ (x + y) + φ (x - y)) / 2| := abs_sub _ _
                _ = |φ x| + |φ (x + y) + φ (x - y)| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                _ ≤ |φ x| + (|φ (x + y)| + |φ (x - y)|) / 2 := by linarith [abs_add_le (φ (x + y)) (φ (x - y))]
                _ ≤ 2 * max M₀ 0 := by linarith
            dsimp only [g_y]; rw [indicator_of_mem hmemc]
            have h2' : |φ x - (φ (x + y) + φ (x - y)) / 2| / ‖y‖ ^ ((n : ℝ) + s) ≤ (2 * max M₀ 0) * ‖y‖ ^ (-((n : ℝ) + s)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg hyn.le]
              exact mul_le_mul_of_nonneg_right hbd (by positivity)
            linarith [indicator_nonneg (s := Metric.ball (0 : Space n) 1)
              (f := fun w => M₂ * ‖w‖ ^ (-((n : ℝ) + s - 2))) (fun _ _ => by positivity) y]
      simp_rw [← integral_indicator measurableSet_ball.compl]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun y => ‖(φ x - (φ (x + y) + φ (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)‖) ?_ ?_ hφ_y_int.norm ?_
      · filter_upwards with δ
        exact hφ_y_int.aestronglyMeasurable.indicator measurableSet_ball.compl
      · filter_upwards with δ
        filter_upwards with y
        exact norm_indicator_le_norm_self _ _
      · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Space n))] with y hy0
        have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hyn] with δ hδ
        rw [indicator_of_mem (by rw [mem_compl_iff, Metric.mem_ball, dist_zero_right]; linarith [hδ.2])]
  have hlim_rhs : Tendsto (fun δ : ℝ => ∫ x : Space n, φ x * T_trunc n s δ (L_eps ε) x)
      (𝓝[>] 0) (𝓝 (∫ x : Space n, φ x * K_kernel n s ε x)) := by
    -- Uniform bound on |T_trunc n s δ (L_eps ε) x| for x ∈ ball 0 R₀
    set Rε : ℝ := ε / 3
    have hRε : 0 < Rε := by dsimp only [Rε]; positivity
    set C0 : ℝ := 2 * (|Real.log ε| + Real.log (1 + ε)) + 2 * Real.log (1 + R₀)
    let g_L : Space n → ℝ := fun y =>
      (Metric.ball (0 : Space n) Rε).indicator (fun w => (7 / ε ^ 2) * ‖w‖ ^ (-((n : ℝ) + s - 2))) y +
      (Metric.ball (0 : Space n) Rε)ᶜ.indicator (fun w => C0 * ‖w‖ ^ (-((n : ℝ) + s)) +
        Real.log (1 + ‖w‖) * ‖w‖ ^ (-((n : ℝ) + s))) y
    have hg_L : Integrable g_L volume := by
      have h1 := IntegrableOn.integrable_indicator
        ((integrableOn_ball_norm_rpow hn (α := (n : ℝ) + s - 2) (by linarith) hRε).const_mul (7 / ε ^ 2))
        measurableSet_ball
      have h2 := IntegrableOn.integrable_indicator
        (((integrableOn_compl_ball_norm_rpow (n := n) (α := (n : ℝ) + s) (by linarith) hRε).const_mul C0).add
          (integrableOn_compl_ball_log_mul_norm_rpow (n := n) (α := (n : ℝ) + s) (by linarith) hRε))
        measurableSet_ball.compl
      exact h1.add h2
    set M_L : ℝ := |OMA.S_mo_397681.normalization n s| * ∫ y : Space n, g_L y
    have hg_L_nn : ∀ y : Space n, 0 ≤ g_L y := fun y =>
      add_nonneg (indicator_nonneg (fun _ _ => by positivity) y)
        (indicator_nonneg (fun w _ => by
          have hC0 : 0 ≤ C0 := by
            dsimp only [C0]
            have := Real.log_nonneg (show 1 ≤ 1 + ε by linarith)
            have := Real.log_nonneg (show 1 ≤ 1 + R₀ by linarith)
            linarith [abs_nonneg (Real.log ε)]
          have hlw : 0 ≤ Real.log (1 + ‖w‖) := Real.log_nonneg (by linarith [norm_nonneg w])
          positivity) y)
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun x => M_L * |φ x|)
      ?_ ?_ (hφ_int.const_mul M_L) ?_
    · filter_upwards [self_mem_nhdsWithin] with δ _
      have hmeas_T : AEStronglyMeasurable (T_trunc n s δ (L_eps ε)) volume := by
        unfold T_trunc
        refine AEStronglyMeasurable.const_mul ?_ _
        refine AEStronglyMeasurable.integral_prod_right' (ν := volume.restrict (Metric.ball (0 : Space n) δ)ᶜ)
          (f := Function.uncurry fun x y : Space n => (L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)) ?_
        have hmeas : Measurable (Function.uncurry fun x y : Space n =>
            (L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)) := by
          unfold Function.uncurry L_eps; fun_prop
        exact hmeas.aestronglyMeasurable
      exact hφ.continuous.aestronglyMeasurable.mul hmeas_T
    · filter_upwards [self_mem_nhdsWithin] with δ _
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, mul_comm M_L]
      by_cases hφ0 : φ x = 0
      · simp [hφ0]
      · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hxR : ‖x‖ < R₀ := by
          have := hR₀_sub (subset_tsupport φ hφ0)
          rwa [Metric.mem_ball, dist_zero_right] at this
        unfold T_trunc
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hdom_L : ∀ᵐ y : Space n ∂volume.restrict (Metric.ball (0 : Space n) δ)ᶜ,
            ‖(L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)‖ ≤ g_L y := by
          filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : Space n)))] with y hy0
          have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hyn _)]
          by_cases hyR : ‖y‖ < Rε
          · have hmem : y ∈ Metric.ball (0 : Space n) Rε := by rwa [Metric.mem_ball, dist_zero_right]
            have hy_sq : ‖y‖ ^ 2 ≤ (‖x‖ ^ 2 + ε ^ 2) / 8 := by
              dsimp only [Rε] at hyR
              have : ‖y‖ ^ 2 ≤ ε ^ 2 / 9 := by nlinarith [norm_nonneg y]
              nlinarith [sq_nonneg ‖x‖, sq_nonneg ε]
            have hd := L_eps_second_diff_bound (ε := ε) x y (by positivity) hy_sq
            have hdiv : 7 * ‖y‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤ (7 / ε ^ 2) * ‖y‖ ^ 2 := by
              rw [div_mul_eq_mul_div]
              exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hε) (by linarith [sq_nonneg ‖x‖])
            have hpow : ‖y‖ ^ 2 / ‖y‖ ^ ((n : ℝ) + s) = ‖y‖ ^ (-((n : ℝ) + s - 2)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg hyn.le, ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_add hyn]
              congr 1; push_cast; ring
            dsimp only [g_L]; rw [indicator_of_mem hmem]
            have h1' : |L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2| / ‖y‖ ^ ((n : ℝ) + s) ≤
                (7 / ε ^ 2) * ‖y‖ ^ (-((n : ℝ) + s - 2)) := by
              calc
                _ ≤ ((7 / ε ^ 2) * ‖y‖ ^ 2) / ‖y‖ ^ ((n : ℝ) + s) :=
                  div_le_div_of_nonneg_right (hd.trans hdiv) (by positivity)
                _ = (7 / ε ^ 2) * (‖y‖ ^ 2 / ‖y‖ ^ ((n : ℝ) + s)) := by ring
                _ = _ := by rw [hpow]
            have h2nn : 0 ≤ (Metric.ball (0 : Space n) Rε)ᶜ.indicator
                (fun w => C0 * ‖w‖ ^ (-((n : ℝ) + s)) + Real.log (1 + ‖w‖) * ‖w‖ ^ (-((n : ℝ) + s))) y :=
              indicator_nonneg (fun w _ => by
                have hC0 : 0 ≤ C0 := by
                  dsimp only [C0]
                  have := Real.log_nonneg (show 1 ≤ 1 + ε by linarith)
                  have := Real.log_nonneg (show 1 ≤ 1 + R₀ by linarith)
                  linarith [abs_nonneg (Real.log ε)]
                have hlw : 0 ≤ Real.log (1 + ‖w‖) := Real.log_nonneg (by linarith [norm_nonneg w])
                positivity) y
            linarith
          · push Not at hyR
            have hmemc : y ∈ (Metric.ball (0 : Space n) Rε)ᶜ := by rw [mem_compl_iff, Metric.mem_ball, dist_zero_right]; linarith
            have hlog_add : ∀ z : Space n, ‖z‖ ≤ R₀ + ‖y‖ →
                Real.log (1 + ‖z‖) ≤ Real.log (1 + R₀) + Real.log (1 + ‖y‖) := by
              intro z hz
              have htri : 1 + ‖z‖ ≤ (1 + R₀) * (1 + ‖y‖) := by nlinarith [norm_nonneg y]
              calc
                Real.log (1 + ‖z‖) ≤ Real.log ((1 + R₀) * (1 + ‖y‖)) := Real.log_le_log (by positivity) htri
                _ = Real.log (1 + R₀) + Real.log (1 + ‖y‖) := Real.log_mul (by positivity) (by positivity)
            have hb0 : |L_eps ε x| ≤ |Real.log ε| + Real.log (1 + ε) + Real.log (1 + R₀) := by
              have h := L_eps_abs_bound hε x
              have hl : Real.log (1 + ‖x‖) ≤ Real.log (1 + R₀) := Real.log_le_log (by positivity) (by linarith)
              linarith
            have hb1 : |L_eps ε (x + y)| ≤ |Real.log ε| + Real.log (1 + ε) + Real.log (1 + R₀) + Real.log (1 + ‖y‖) := by
              have h := L_eps_abs_bound hε (x + y)
              have hl := hlog_add (x + y) (by linarith [norm_add_le x y])
              linarith
            have hb2 : |L_eps ε (x - y)| ≤ |Real.log ε| + Real.log (1 + ε) + Real.log (1 + R₀) + Real.log (1 + ‖y‖) := by
              have h := L_eps_abs_bound hε (x - y)
              have hl := hlog_add (x - y) (by linarith [norm_sub_le x y])
              linarith
            have hnum : |L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2| ≤ C0 + Real.log (1 + ‖y‖) := by
              have htri : |L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2| ≤
                  |L_eps ε x| + (|L_eps ε (x + y)| + |L_eps ε (x - y)|) / 2 := by
                calc
                  _ ≤ |L_eps ε x| + |(L_eps ε (x + y) + L_eps ε (x - y)) / 2| := abs_sub _ _
                  _ = |L_eps ε x| + |L_eps ε (x + y) + L_eps ε (x - y)| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                  _ ≤ |L_eps ε x| + (|L_eps ε (x + y)| + |L_eps ε (x - y)|) / 2 := by linarith [abs_add_le (L_eps ε (x + y)) (L_eps ε (x - y))]
              dsimp only [C0]; linarith
            dsimp only [g_L]; rw [indicator_of_mem hmemc]
            have h2' : |L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2| / ‖y‖ ^ ((n : ℝ) + s) ≤
                C0 * ‖y‖ ^ (-((n : ℝ) + s)) + Real.log (1 + ‖y‖) * ‖y‖ ^ (-((n : ℝ) + s)) := by
              calc
                _ ≤ (C0 + Real.log (1 + ‖y‖)) / ‖y‖ ^ ((n : ℝ) + s) := div_le_div_of_nonneg_right hnum (by positivity)
                _ = _ := by rw [div_eq_mul_inv, ← Real.rpow_neg hyn.le]; ring
            linarith [indicator_nonneg (s := Metric.ball (0 : Space n) Rε)
              (f := fun w => (7 / ε ^ 2) * ‖w‖ ^ (-((n : ℝ) + s - 2))) (fun _ _ => by positivity) y]
        calc
          |∫ y in (Metric.ball (0 : Space n) δ)ᶜ, (L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)|
            ≤ ∫ y in (Metric.ball (0 : Space n) δ)ᶜ, ‖(L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)‖ := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun y : Space n => (L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s))
          _ ≤ ∫ y in (Metric.ball (0 : Space n) δ)ᶜ, g_L y :=
              integral_mono_ae ((integrable_L_eps_second_diff hn hs0 hs2 hε x).integrableOn.norm)
                hg_L.integrableOn hdom_L
          _ ≤ ∫ y : Space n, g_L y :=
              setIntegral_le_integral hg_L (ae_of_all _ hg_L_nn)
    · filter_upwards with x
      rw [← fracLap_L_eps_eq_K hn hs0 hs2 hε x]
      apply Tendsto.const_mul
      unfold T_trunc OMA.S_mo_397681.fractionalLaplacian
      apply Tendsto.const_mul
      have hintL := integrable_L_eps_second_diff hn hs0 hs2 hε x
      simp_rw [← integral_indicator measurableSet_ball.compl]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun y => ‖(L_eps ε x - (L_eps ε (x + y) + L_eps ε (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)‖)
        ?_ ?_ hintL.norm ?_
      · filter_upwards with δ
        exact hintL.aestronglyMeasurable.indicator measurableSet_ball.compl
      · filter_upwards with δ
        filter_upwards with y
        exact norm_indicator_le_norm_self _ _
      · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Space n))] with y hy0
        have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hyn] with δ hδ
        rw [indicator_of_mem (by rw [mem_compl_iff, Metric.mem_ball, dist_zero_right]; linarith [hδ.2])]
  have hlim_rhs' : Tendsto (fun δ : ℝ => ∫ x : Space n, L_eps ε x * T_trunc n s δ φ x)
      (𝓝[>] 0) (𝓝 (∫ x : Space n, φ x * K_kernel n s ε x)) := by
    refine hlim_rhs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hsym_delta δ hδ).symm
  exact tendsto_nhds_unique hlim_lhs hlim_rhs'

-- ε → 0+ limit of LHS: ∫ L_eps ε * (-Δ)^(s/2) φ → ∫ log ‖x‖ * (-Δ)^(s/2) φ
lemma tendsto_pairing_lhs {n : ℕ} {s : ℝ} (hn : 1 ≤ n) (hs0 : 0 < s) (hs2 : s < 2)
    {φ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ x : Space n, L_eps ε x * OMA.S_mo_397681.fractionalLaplacian n s φ x)
      (𝓝[>] 0) (𝓝 (∫ x : Space n, Real.log ‖x‖ * OMA.S_mo_397681.fractionalLaplacian n s φ x)) := by
  have : Nontrivial (Space n) := nontrivial_space hn
  obtain ⟨R₀, C₁, C₂, hR₀1, hC₁, hC₂, _, hT_unif, hT_tail⟩ := T_trunc_phi_bounds hn hs0 hs2 hφ hsupp
  have hT0_eq : ∀ x : Space n, OMA.S_mo_397681.fractionalLaplacian n s φ x = T_trunc n s 0 φ x := by
    intro x; unfold T_trunc OMA.S_mo_397681.fractionalLaplacian; simp
  have hmeas_fl : AEStronglyMeasurable (OMA.S_mo_397681.fractionalLaplacian n s φ) volume := by
    have heq : OMA.S_mo_397681.fractionalLaplacian n s φ = T_trunc n s 0 φ := funext hT0_eq
    rw [heq]; unfold T_trunc
    refine AEStronglyMeasurable.const_mul ?_ _
    refine AEStronglyMeasurable.integral_prod_right' (ν := volume.restrict (Metric.ball (0 : Space n) 0)ᶜ)
      (f := Function.uncurry fun x y : Space n => (φ x - (φ (x + y) + φ (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)) ?_
    have hmeas : Measurable (Function.uncurry fun x y : Space n =>
        (φ x - (φ (x + y) + φ (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + s)) := by
      unfold Function.uncurry
      have h1' : Measurable (fun p : Space n × Space n => φ p.1) := hφ.continuous.measurable.comp measurable_fst
      have h2' : Measurable (fun p : Space n × Space n => φ (p.1 + p.2)) :=
        hφ.continuous.measurable.comp (measurable_fst.add measurable_snd)
      have h3' : Measurable (fun p : Space n × Space n => φ (p.1 - p.2)) :=
        hφ.continuous.measurable.comp (measurable_fst.sub measurable_snd)
      exact (h1'.sub ((h2'.add h3').div_const 2)).div (by fun_prop)
    exact hmeas.aestronglyMeasurable
  let g_dom : Space n → ℝ := fun x =>
    (Metric.ball (0 : Space n) (2 * R₀)).indicator
      (fun z => C₁ * (|Real.log ‖z‖| + 2 * Real.log (1 + 2 * R₀))) x +
    (Metric.ball (0 : Space n) (2 * R₀))ᶜ.indicator
      (fun z => (2 * C₂) * (Real.log (1 + ‖z‖) * ‖z‖ ^ (-((n : ℝ) + s)))) x
  have hg_dom : Integrable g_dom volume := by
    have h1a := integrableOn_ball_abs_log hn (by positivity : 0 < 2 * R₀)
    have h1b : IntegrableOn (fun _ : Space n => 2 * Real.log (1 + 2 * R₀)) (Metric.ball (0 : Space n) (2 * R₀)) :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have h1 := IntegrableOn.integrable_indicator ((h1a.add h1b).const_mul C₁) measurableSet_ball
    have h2 := IntegrableOn.integrable_indicator
      ((integrableOn_compl_ball_log_mul_norm_rpow (n := n) (α := (n : ℝ) + s) (by linarith) (by positivity : 0 < 2 * R₀)).const_mul (2 * C₂))
      measurableSet_ball.compl
    exact h1.add h2
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence g_dom ?_ ?_ hg_dom ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε _
    exact (by unfold L_eps; fun_prop : Measurable _).aestronglyMeasurable.mul hmeas_fl
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Space n))] with x hx
    rw [Real.norm_eq_abs, abs_mul, hT0_eq x]
    have hLb := L_eps_abs_unif_bound hε.1 hε.2 hx
    by_cases hxR : ‖x‖ < 2 * R₀
    · have hmem : x ∈ Metric.ball (0 : Space n) (2 * R₀) := by rwa [Metric.mem_ball, dist_zero_right]
      have hL1 : |L_eps ε x| ≤ |Real.log ‖x‖| + 2 * Real.log (1 + 2 * R₀) := by
        have h1 : (Metric.ball (0 : Space n) 1).indicator (fun w => |Real.log ‖w‖|) x ≤ |Real.log ‖x‖| :=
          indicator_le_self' (fun _ _ => abs_nonneg _) x
        have h2 : Real.log (1 + ‖x‖) ≤ Real.log (1 + 2 * R₀) := Real.log_le_log (by positivity) (by linarith)
        linarith
      have hT1 := hT_unif 0 x le_rfl
      dsimp only [g_dom]
      rw [indicator_of_mem hmem]
      have h1 : |L_eps ε x| * |T_trunc n s 0 φ x| ≤ C₁ * (|Real.log ‖x‖| + 2 * Real.log (1 + 2 * R₀)) := by
        have hlR : 0 ≤ Real.log (1 + 2 * R₀) := Real.log_nonneg (by linarith)
        calc
          _ ≤ (|Real.log ‖x‖| + 2 * Real.log (1 + 2 * R₀)) * C₁ :=
            mul_le_mul hL1 hT1 (abs_nonneg _) (by linarith [abs_nonneg (Real.log ‖x‖)])
          _ = _ := by ring
      have h2nn : 0 ≤ (Metric.ball (0 : Space n) (2 * R₀))ᶜ.indicator
          (fun z => (2 * C₂) * (Real.log (1 + ‖z‖) * ‖z‖ ^ (-((n : ℝ) + s)))) x :=
        indicator_nonneg (fun z _ => by
          have : 0 ≤ Real.log (1 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
          positivity) x
      linarith
    · push Not at hxR
      have hmemc : x ∈ (Metric.ball (0 : Space n) (2 * R₀))ᶜ := by
        rw [mem_compl_iff, Metric.mem_ball, dist_zero_right]; linarith
      have hnot1 : x ∉ Metric.ball (0 : Space n) 1 := by
        rw [Metric.mem_ball, dist_zero_right]; linarith
      rw [indicator_of_notMem hnot1, zero_add] at hLb
      have hT2 := hT_tail 0 x le_rfl hxR
      dsimp only [g_dom]
      rw [indicator_of_mem hmemc]
      have h1 : |L_eps ε x| * |T_trunc n s 0 φ x| ≤
          (2 * C₂) * (Real.log (1 + ‖x‖) * ‖x‖ ^ (-((n : ℝ) + s))) := by
        have hlogx : 0 ≤ Real.log (1 + ‖x‖) := Real.log_nonneg (by linarith [norm_nonneg x])
        calc
          _ ≤ (2 * Real.log (1 + ‖x‖)) * (C₂ * ‖x‖ ^ (-((n : ℝ) + s))) :=
            mul_le_mul hLb hT2 (abs_nonneg _) (by linarith)
          _ = _ := by ring
      have h1nn : 0 ≤ (Metric.ball (0 : Space n) (2 * R₀)).indicator
          (fun z => C₁ * (|Real.log ‖z‖| + 2 * Real.log (1 + 2 * R₀))) x :=
        indicator_nonneg (fun z _ => by
          have : 0 ≤ Real.log (1 + 2 * R₀) := Real.log_nonneg (by linarith)
          exact mul_nonneg hC₁ (by linarith [abs_nonneg (Real.log ‖z‖)])) x
      linarith
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Space n))] with x hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hLlim : Tendsto (fun ε : ℝ => L_eps ε x) (𝓝[>] 0) (𝓝 (Real.log ‖x‖)) := by
      have hcont : ContinuousAt (fun ε : ℝ => L_eps ε x) 0 := by
        unfold L_eps
        exact continuousAt_const.mul ((continuousAt_const.add (continuousAt_id.pow 2)).log (by simp [hx0.ne']))
      have hval : L_eps 0 x = Real.log ‖x‖ := by
        unfold L_eps
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.log_pow]
        push_cast; ring
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact hLlim.mul_const _

-- Uniform bound |K_kernel n s ε x| ≤ C_K * ‖x‖ ^ (-s)
lemma K_kernel_abs_bound (n : ℕ) {s : ℝ} (hn : 1 ≤ n) (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ {ε : ℝ} {x : Space n}, 0 < ε → x ≠ 0 →
      |K_kernel n s ε x| ≤ C_K * ‖x‖ ^ (-s) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hs_pos : (0 : ℝ) < 1 - s / 2 := by linarith
  have hbeta : IntegrableOn (fun t : ℝ => t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2)) (Ioo 0 1) := by
    simpa [show (1 - s / 2) - 1 = -s / 2 by ring] using integrableOn_Ioo_beta hn_pos hs_pos
  set B₀ : ℝ := ∫ t in Ioo (0 : ℝ) 1, t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2)
  have hB₀ : 0 ≤ B₀ := setIntegral_nonneg measurableSet_Ioo fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
  set P : ℝ := |(2 : ℝ) ^ (s - 1) * Real.Gamma (s / 2) / Real.Gamma (1 - s / 2)|
  refine ⟨P * (((n : ℝ) + s) * B₀), by positivity, ?_⟩
  intro ε x hε hx
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  unfold K_kernel
  rw [abs_mul, abs_neg]
  have hint_t : IntegrableOn (fun t : ℝ => K_integrand n s ε ‖x‖ t) (Ioo 0 1) := by
    refine (hbeta.const_mul (((n : ℝ) + s) * ‖x‖ ^ (-s))).mono'
      (by unfold K_integrand; fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    exact K_integrand_bound n hs0 hs2 hε hr ht.1 ht.2
  have hle : |∫ t in Ioo (0 : ℝ) 1, K_integrand n s ε ‖x‖ t| ≤ (((n : ℝ) + s) * B₀) * ‖x‖ ^ (-s) := by
    calc
      |∫ t in Ioo (0 : ℝ) 1, K_integrand n s ε ‖x‖ t|
        ≤ ∫ t in Ioo (0 : ℝ) 1, ‖K_integrand n s ε ‖x‖ t‖ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun t : ℝ => K_integrand n s ε ‖x‖ t)
      _ ≤ ∫ t in Ioo (0 : ℝ) 1, ((n : ℝ) + s) * ‖x‖ ^ (-s) * (t ^ ((n : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2)) :=
        setIntegral_mono_on hint_t.norm (hbeta.const_mul _) measurableSet_Ioo fun t ht => by
          rw [Real.norm_eq_abs]; exact K_integrand_bound n hs0 hs2 hε hr ht.1 ht.2
      _ = (((n : ℝ) + s) * B₀) * ‖x‖ ^ (-s) := by rw [integral_const_mul]; ring
  calc
    P * |∫ t in Ioo (0 : ℝ) 1, K_integrand n s ε ‖x‖ t|
      ≤ P * ((((n : ℝ) + s) * B₀) * ‖x‖ ^ (-s)) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = P * (((n : ℝ) + s) * B₀) * ‖x‖ ^ (-s) := by ring

-- Part 2: Distributional identity for s < n
lemma part2_distributional (n : ℕ) (s : ℝ) (hn : 1 ≤ n) (hs0 : 0 < s) (hs2 : s < 2)
    (hsn : s < (n : ℝ)) (φ : Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    (∫ x : Space n, Real.log ‖x‖ * OMA.S_mo_397681.fractionalLaplacian n s φ x) =
      OMA.S_mo_397681.coefficient n s * ∫ x : Space n, φ x / ‖x‖ ^ s := by
  have : Nontrivial (Space n) := nontrivial_space hn
  have hlim_lhs := tendsto_pairing_lhs hn hs0 hs2 hφ hsupp
  obtain ⟨M₀, hM₀⟩ := hsupp.exists_bound_of_continuous hφ.continuous
  obtain ⟨R, hRsub⟩ := hsupp.isBounded.subset_ball (0 : Space n)
  set R₀ : ℝ := max R 1
  have hR₀ : 0 < R₀ := by positivity
  have hR₀_sub : tsupport φ ⊆ Metric.ball (0 : Space n) R₀ :=
    hRsub.trans (Metric.ball_subset_ball (le_max_left R 1))
  obtain ⟨C_K, hCK, hKbd⟩ := K_kernel_abs_bound n hn hs0 hs2
  let g_rhs : Space n → ℝ :=
    (Metric.ball (0 : Space n) R₀).indicator (fun x => (max M₀ 0 * C_K) * ‖x‖ ^ (-s))
  have hg_rhs : Integrable g_rhs volume :=
    IntegrableOn.integrable_indicator
      ((integrableOn_ball_norm_rpow hn hsn hR₀).const_mul (max M₀ 0 * C_K)) measurableSet_ball
  have hlim_rhs : Tendsto (fun ε : ℝ => ∫ x : Space n, φ x * K_kernel n s ε x)
      (𝓝[>] 0) (𝓝 (OMA.S_mo_397681.coefficient n s * ∫ x : Space n, φ x / ‖x‖ ^ s)) := by
    have heq_target : OMA.S_mo_397681.coefficient n s * (∫ x : Space n, φ x / ‖x‖ ^ s) =
        ∫ x : Space n, φ x * (OMA.S_mo_397681.coefficient n s / ‖x‖ ^ s) := by
      rw [← integral_const_mul]; congr 1; funext x; ring
    rw [heq_target]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence g_rhs ?_ ?_ hg_rhs ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have hmeas_K : AEStronglyMeasurable (K_kernel n s ε) volume := by
        unfold K_kernel
        refine AEStronglyMeasurable.const_mul ?_ _
        refine AEStronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo (0 : ℝ) 1))
          (f := Function.uncurry fun (x : Space n) (t : ℝ) => K_integrand n s ε ‖x‖ t) ?_
        have hmeas : Measurable (Function.uncurry fun (x : Space n) (t : ℝ) => K_integrand n s ε ‖x‖ t) := by
          unfold Function.uncurry K_integrand; fun_prop
        exact hmeas.aestronglyMeasurable
      exact hφ.continuous.aestronglyMeasurable.mul hmeas_K
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Space n))] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hφ0 : φ x = 0
      · rw [hφ0, abs_zero, zero_mul]
        exact indicator_nonneg (fun _ _ => by positivity) x
      · have hmem : x ∈ Metric.ball (0 : Space n) R₀ := hR₀_sub (subset_tsupport φ hφ0)
        have hφb : |φ x| ≤ max M₀ 0 := (by simpa [Real.norm_eq_abs] using hM₀ x : |φ x| ≤ M₀).trans (le_max_left M₀ 0)
        dsimp only [g_rhs]; rw [indicator_of_mem hmem]
        calc
          |φ x| * |K_kernel n s ε x|
            ≤ max M₀ 0 * (C_K * ‖x‖ ^ (-s)) := mul_le_mul hφb (hKbd hε hx) (abs_nonneg _) (le_max_right M₀ 0)
          _ = max M₀ 0 * C_K * ‖x‖ ^ (-s) := by ring
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Space n))] with x hx
      exact (K_kernel_tendsto n hn hs0 hs2 hx).const_mul (φ x)
  have hlim_rhs' : Tendsto (fun ε : ℝ => ∫ x : Space n, L_eps ε x * OMA.S_mo_397681.fractionalLaplacian n s φ x)
      (𝓝[>] 0) (𝓝 (OMA.S_mo_397681.coefficient n s * ∫ x : Space n, φ x / ‖x‖ ^ s)) := by
    refine hlim_rhs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (pairing_L_eps_eq_K hn hs0 hs2 hε hφ hsupp).symm
  exact tendsto_nhds_unique hlim_lhs hlim_rhs'

-- Linear isometry equivalence between Space 1 and ℝ
noncomputable def equivSpace1 : Space 1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun r := EuclideanSpace.single (0 : Fin 1) r
  left_inv x := by
    ext i
    fin_cases i
    simp
  right_inv r := by simp
  map_add' x y := rfl
  map_smul' c x := rfl
  norm_map' x := by
    have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs]
    have h1 : 0 ≤ ‖x‖ := norm_nonneg x
    have h2 : 0 ≤ |x 0| := abs_nonneg _
    change |x 0| = ‖x‖
    nlinarith

-- Part 3: 1D distributional identity for 1 ≤ s < 2 (Dirac mass at s = 1, Hadamard part for 1 < s < 2)
lemma part3_dim_one (s : ℝ) (hs1 : 1 ≤ s) (hs2 : s < 2)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    (∫ x : ℝ, Real.log |x| * OMA.S_mo_397681.fractionalLaplacian 1 s φ x) =
      if s = 1 then -(Real.pi * φ 0)
      else OMA.S_mo_397681.coefficient 1 s * ∫ x : ℝ, (φ x - φ 0) / |x| ^ s := by
  have hs0 : 0 < s := by linarith
  let e : Space 1 ≃ₗᵢ[ℝ] ℝ := equivSpace1
  have hemp : MeasurePreserving e volume volume := e.measurePreserving
  have hemps : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
  let ψ : Space 1 → ℝ := fun x => φ (e x)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp e.toContinuousLinearEquiv.contDiff
  have hψ_supp : HasCompactSupport ψ := hsupp.comp_homeomorph e.toHomeomorph
  have hfl_eq : ∀ x : Space 1,
      OMA.S_mo_397681.fractionalLaplacian 1 s ψ x =
        OMA.S_mo_397681.fractionalLaplacian 1 s φ (e x) := by
    intro x
    unfold OMA.S_mo_397681.fractionalLaplacian
    congr 1
    rw [← hemp.integral_comp e.toHomeomorph.measurableEmbedding]
    congr 1; funext y
    have hnorm : ‖e y‖ = ‖y‖ := e.norm_map y
    dsimp only [ψ]
    rw [map_add, map_sub, hnorm]
  have hlhs_eq : (∫ x : ℝ, Real.log |x| * OMA.S_mo_397681.fractionalLaplacian 1 s φ x) =
      ∫ x : Space 1, Real.log ‖x‖ * OMA.S_mo_397681.fractionalLaplacian 1 s ψ x := by
    rw [← hemp.integral_comp e.toHomeomorph.measurableEmbedding]
    congr 1; funext x
    have hnorm : |e x| = ‖x‖ := by rw [← Real.norm_eq_abs, e.norm_map]
    rw [hnorm, hfl_eq x]
  rw [hlhs_eq]
  have hlim_lhs := tendsto_pairing_lhs (n := 1) le_rfl hs0 hs2 hψ hψ_supp
  -- Transport pairing_L_eps_eq_K to ℝ
  have hpair_R : ∀ ε : ℝ, 0 < ε →
      (∫ x : Space 1, L_eps ε x * OMA.S_mo_397681.fractionalLaplacian 1 s ψ x) =
        ∫ x : ℝ, φ x * K_kernel 1 s ε (e.symm x) := by
    intro ε hε
    rw [pairing_L_eps_eq_K (n := 1) le_rfl hs0 hs2 hε hψ hψ_supp]
    simpa [ψ] using (hemps.integral_comp e.symm.toHomeomorph.measurableEmbedding
      (fun y => ψ y * K_kernel 1 s ε y)).symm
  split_ifs with hs_eq
  · -- Case s = 1: Poisson kernel gives -(π * φ 0)
    subst hs_eq
    obtain ⟨M₀, hM₀⟩ := hsupp.exists_bound_of_continuous hφ.continuous
    have hlim_rhs : Tendsto (fun ε : ℝ => ∫ x : ℝ, φ x * K_kernel 1 1 ε (e.symm x))
        (𝓝[>] 0) (𝓝 (-(Real.pi * φ 0))) := by
      have hrew : ∀ ε : ℝ, 0 < ε →
          (∫ x : ℝ, φ x * K_kernel 1 1 ε (e.symm x)) =
            -(∫ u : ℝ, φ (ε * u) * (1 + u ^ 2)⁻¹) := by
        intro ε hε
        have hK : ∀ x : ℝ, K_kernel 1 1 ε (e.symm x) = -ε / (ε ^ 2 + x ^ 2) := by
          intro x
          rw [K_kernel_one_one hε (e.symm x)]
          have hn : ‖e.symm x‖ = |x| := by rw [e.symm.norm_map, Real.norm_eq_abs]
          rw [hn, sq_abs]
        simp_rw [hK]
        have hcomp := MeasureTheory.Measure.integral_comp_mul_left
          (fun x : ℝ => φ x * (-ε / (ε ^ 2 + x ^ 2))) ε
        simp only [smul_eq_mul, abs_inv, abs_of_pos hε] at hcomp
        have hεne : ε ≠ 0 := hε.ne'
        have hmul : (∫ x : ℝ, φ x * (-ε / (ε ^ 2 + x ^ 2))) =
            ε * ∫ u : ℝ, φ (ε * u) * (-ε / (ε ^ 2 + (ε * u) ^ 2)) := by
          have := congrArg (fun z => ε * z) hcomp
          simpa [← mul_assoc, mul_inv_cancel₀ hεne] using this.symm
        rw [hmul, ← integral_const_mul, ← integral_neg]
        congr 1; funext u
        have hden : 1 + u ^ 2 ≠ 0 := by positivity
        field_simp [hεne, hden]
      have hlim_u : Tendsto (fun ε : ℝ => -(∫ u : ℝ, φ (ε * u) * (1 + u ^ 2)⁻¹))
          (𝓝[>] 0) (𝓝 (-(Real.pi * φ 0))) := by
        have hlim_pos : Tendsto (fun ε : ℝ => ∫ u : ℝ, φ (ε * u) * (1 + u ^ 2)⁻¹)
            (𝓝[>] 0) (𝓝 (Real.pi * φ 0)) := by
          have htarget : Real.pi * φ 0 = ∫ u : ℝ, φ 0 * (1 + u ^ 2)⁻¹ := by
            rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]
          rw [htarget]
          refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
            (fun u : ℝ => max M₀ 0 * (1 + u ^ 2)⁻¹) ?_ ?_ (integrable_inv_one_add_sq.const_mul _) ?_
          · filter_upwards with ε
            have hc2 : Continuous (fun u : ℝ => (1 + u ^ 2)⁻¹) :=
              (continuous_const.add (continuous_id.pow 2)).inv₀ fun u =>
                (show (0 : ℝ) < 1 + u ^ 2 by positivity).ne'
            exact ((hφ.continuous.comp (continuous_const.mul continuous_id)).mul hc2).aestronglyMeasurable
          · filter_upwards with ε
            filter_upwards with u
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + u ^ 2))]
            have hbd : |φ (ε * u)| ≤ max M₀ 0 :=
              (by simpa [Real.norm_eq_abs] using hM₀ (ε * u) : |φ (ε * u)| ≤ M₀).trans (le_max_left M₀ 0)
            exact mul_le_mul_of_nonneg_right hbd (by positivity)
          · filter_upwards with u
            have h0 : Tendsto (fun ε : ℝ => φ (ε * u)) (𝓝[>] 0) (𝓝 (φ 0)) := by
              have hc : ContinuousAt (fun ε : ℝ => φ (ε * u)) 0 :=
                (hφ.continuous.comp (continuous_id.mul continuous_const)).continuousAt
              simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
            exact h0.mul_const _
        exact hlim_pos.neg
      refine hlim_u.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hrew ε hε).symm
    have hlim_rhs' : Tendsto (fun ε : ℝ => ∫ x : Space 1, L_eps ε x * OMA.S_mo_397681.fractionalLaplacian 1 1 ψ x)
        (𝓝[>] 0) (𝓝 (-(Real.pi * φ 0))) := by
      refine hlim_rhs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hpair_R ε hε).symm
    exact tendsto_nhds_unique hlim_lhs hlim_rhs'
  · -- Case 1 < s < 2: zero-integral cancellation + DCT
    have hs_gt1 : 1 < s := lt_of_le_of_ne hs1 (Ne.symm hs_eq)
    obtain ⟨M₀, hM₀⟩ := hsupp.exists_bound_of_continuous hφ.continuous
    obtain ⟨M₁, hM₁⟩ := (hsupp.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv (by simp))
    have hlip : ∀ x : ℝ, |φ x - φ 0| ≤ max M₁ 0 * |x| := by
      intro x
      have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (hφ.differentiable (by simp)).differentiableAt)
        (fun z _ => (hM₁ z).trans (le_max_left M₁ 0)) (mem_univ (0 : ℝ)) (mem_univ x)
      simpa [Real.norm_eq_abs] using h
    obtain ⟨C_K, hCK, hKbd⟩ := K_kernel_abs_bound 1 le_rfl hs0 hs2
    -- Zero integral of K_kernel 1 s ε (e.symm ·) on ℝ
    have hK_zero : ∀ ε : ℝ, 0 < ε → (∫ x : ℝ, K_kernel 1 s ε (e.symm x)) = 0 := by
      intro ε hε
      have hrew : (fun x : ℝ => K_kernel 1 s ε (e.symm x)) =
          fun x => -((2 : ℝ) ^ (s - 1) * Real.Gamma (s / 2) / Real.Gamma (1 - s / 2)) *
            ∫ t in Ioo (0 : ℝ) 1, K_integrand 1 s ε |x| t := by
        funext x; unfold K_kernel
        have hn : ‖e.symm x‖ = |x| := by rw [e.symm.norm_map, Real.norm_eq_abs]
        rw [hn]
      rw [hrew, integral_const_mul, integral_K_one_s_zero hs_gt1 hs2 hε, mul_zero]
    have hK_int : ∀ ε : ℝ, 0 < ε → Integrable (fun x : ℝ => K_kernel 1 s ε (e.symm x)) volume := by
      intro ε hε
      have hjb : Integrable (fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-s / 2)) volume := by
        simpa [neg_div] using integrable_rpow_neg_one_add_norm_sq (E := ℝ) (r := s) (by simp; linarith)
      have hbeta : IntegrableOn (fun t : ℝ => t ^ ((1 : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2)) (Ioo 0 1) := by
        simpa [show (1 - s / 2) - 1 = -s / 2 by ring] using
          integrableOn_Ioo_beta (u := (1 : ℝ) / 2) (v := 1 - s / 2) (by norm_num) (by linarith)
      set B₀ : ℝ := ∫ t in Ioo (0 : ℝ) 1, t ^ ((1 : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2)
      set P : ℝ := |(2 : ℝ) ^ (s - 1) * Real.Gamma (s / 2) / Real.Gamma (1 - s / 2)|
      set C_ε : ℝ := max (P * ((1 + s) * ε ^ (-s) * B₀ * 2 ^ (s / 2))) (C_K * 2 ^ (s / 2))
      refine (hjb.const_mul C_ε).mono' ?_ ?_
      · have hmeas_K : AEStronglyMeasurable (K_kernel 1 s ε) volume := by
          unfold K_kernel
          refine AEStronglyMeasurable.const_mul ?_ _
          refine AEStronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo (0 : ℝ) 1))
            (f := Function.uncurry fun (x : Space 1) (t : ℝ) => K_integrand 1 s ε ‖x‖ t) ?_
          have hmeas : Measurable (Function.uncurry fun (x : Space 1) (t : ℝ) => K_integrand 1 s ε ‖x‖ t) := by
            unfold Function.uncurry K_integrand; fun_prop
          exact hmeas.aestronglyMeasurable
        exact hmeas_K.comp_measurePreserving hemps
      · filter_upwards with x
        rw [Real.norm_eq_abs]
        by_cases hx1 : |x| ≤ 1
        · have hB₀ : 0 ≤ B₀ := setIntegral_nonneg measurableSet_Ioo fun t ht =>
            mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
          have h1 : |K_kernel 1 s ε (e.symm x)| ≤ P * ((1 + s) * ε ^ (-s) * B₀) := by
            unfold K_kernel; rw [abs_mul, abs_neg]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            have hn : ‖e.symm x‖ = |x| := by rw [e.symm.norm_map, Real.norm_eq_abs]
            rw [hn]
            have hint_t : IntegrableOn (fun t : ℝ => K_integrand 1 s ε |x| t) (Ioo 0 1) := by
              refine (hbeta.const_mul ((1 + s) * ε ^ (-s))).mono'
                (by unfold K_integrand; fun_prop : Measurable _).aestronglyMeasurable ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              rw [Real.norm_eq_abs]
              exact K_integrand_one_bound_eps hs0 hs2 hε (abs_nonneg x) ht.1 ht.2
            calc
              |∫ t in Ioo (0 : ℝ) 1, K_integrand 1 s ε |x| t|
                ≤ ∫ t in Ioo (0 : ℝ) 1, ‖K_integrand 1 s ε |x| t‖ := by
                  simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                    (fun t : ℝ => K_integrand 1 s ε |x| t)
              _ ≤ ∫ t in Ioo (0 : ℝ) 1, (1 + s) * ε ^ (-s) * (t ^ ((1 : ℝ) / 2 - 1) * (1 - t) ^ (-s / 2)) :=
                setIntegral_mono_on hint_t.norm (hbeta.const_mul _) measurableSet_Ioo fun t ht => by
                  rw [Real.norm_eq_abs]; exact K_integrand_one_bound_eps hs0 hs2 hε (abs_nonneg x) ht.1 ht.2
              _ = (1 + s) * ε ^ (-s) * B₀ := by rw [integral_const_mul]
          have h2 : (1 : ℝ) ≤ 2 ^ (s / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2) := by
            have hle2 : 1 + ‖x‖ ^ 2 ≤ 2 := by rw [Real.norm_eq_abs]; nlinarith [abs_nonneg x]
            have hpow2 : (2 : ℝ) ^ (-s / 2) ≤ (1 + ‖x‖ ^ 2) ^ (-s / 2) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hle2 (by linarith)
            have hinv : (2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (-s / 2) = 1 := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
            calc
              1 = (2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (-s / 2) := hinv.symm
              _ ≤ (2 : ℝ) ^ (s / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2) := mul_le_mul_of_nonneg_left hpow2 (by positivity)
          have hleC : P * ((1 + s) * ε ^ (-s) * B₀ * 2 ^ (s / 2)) ≤ C_ε := le_max_left _ _
          calc
            |K_kernel 1 s ε (e.symm x)|
              ≤ P * ((1 + s) * ε ^ (-s) * B₀) * 1 := by linarith
            _ ≤ P * ((1 + s) * ε ^ (-s) * B₀) * (2 ^ (s / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = (P * ((1 + s) * ε ^ (-s) * B₀ * 2 ^ (s / 2))) * (1 + ‖x‖ ^ 2) ^ (-s / 2) := by ring
            _ ≤ C_ε * (1 + ‖x‖ ^ 2) ^ (-s / 2) := mul_le_mul_of_nonneg_right hleC (by positivity)
        · push Not at hx1
          have hxne : e.symm x ≠ 0 := by
            intro h; have := congrArg e h; simp at this; rw [this, abs_zero] at hx1; linarith
          have h1 := hKbd hε hxne
          have hn : ‖e.symm x‖ = |x| := by rw [e.symm.norm_map, Real.norm_eq_abs]
          rw [hn] at h1
          have hx0 : 0 < |x| := by linarith
          have h2 : |x| ^ (-s) ≤ 2 ^ (s / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2) := by
            have hle2 : 1 + ‖x‖ ^ 2 ≤ 2 * |x| ^ 2 := by rw [Real.norm_eq_abs]; nlinarith
            have hpow2 : (2 * |x| ^ 2) ^ (-s / 2) ≤ (1 + ‖x‖ ^ 2) ^ (-s / 2) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hle2 (by linarith)
            have hsplit : (2 * |x| ^ 2) ^ (-s / 2) = (2 : ℝ) ^ (-s / 2) * |x| ^ (-s) := by
              rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast |x| 2,
                ← Real.rpow_mul hx0.le, show ((2 : ℕ) : ℝ) * (-s / 2) = -s by push_cast; ring]
            rw [hsplit] at hpow2
            have hinv : (2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (-s / 2) = 1 := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
            calc
              |x| ^ (-s) = (2 : ℝ) ^ (s / 2) * ((2 : ℝ) ^ (-s / 2) * |x| ^ (-s)) := by
                rw [← mul_assoc, hinv, one_mul]
              _ ≤ (2 : ℝ) ^ (s / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2) := mul_le_mul_of_nonneg_left hpow2 (by positivity)
          have hleC : C_K * 2 ^ (s / 2) ≤ C_ε := le_max_right _ _
          calc
            |K_kernel 1 s ε (e.symm x)| ≤ C_K * |x| ^ (-s) := h1
            _ ≤ C_K * (2 ^ (s / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2)) := mul_le_mul_of_nonneg_left h2 hCK
            _ = (C_K * 2 ^ (s / 2)) * (1 + ‖x‖ ^ 2) ^ (-s / 2) := by ring
            _ ≤ C_ε * (1 + ‖x‖ ^ 2) ^ (-s / 2) := mul_le_mul_of_nonneg_right hleC (by positivity)
    have hsub_eq : ∀ ε : ℝ, 0 < ε →
        (∫ x : ℝ, φ x * K_kernel 1 s ε (e.symm x)) =
          ∫ x : ℝ, (φ x - φ 0) * K_kernel 1 s ε (e.symm x) := by
      intro ε hε
      have hK_int_e := hK_int ε hε
      have h1 : Integrable (fun x : ℝ => φ x * K_kernel 1 s ε (e.symm x)) volume := by
        refine (hK_int_e.norm.const_mul (max M₀ 0)).mono'
          (hφ.continuous.aestronglyMeasurable.mul hK_int_e.aestronglyMeasurable) ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have hbd : |φ x| ≤ max M₀ 0 := (by simpa [Real.norm_eq_abs] using hM₀ x : |φ x| ≤ M₀).trans (le_max_left M₀ 0)
        exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
      have h2 : Integrable (fun x : ℝ => φ 0 * K_kernel 1 s ε (e.symm x)) volume :=
        hK_int_e.const_mul (φ 0)
      have hrew : (fun x : ℝ => (φ x - φ 0) * K_kernel 1 s ε (e.symm x)) =
          fun x => φ x * K_kernel 1 s ε (e.symm x) - φ 0 * K_kernel 1 s ε (e.symm x) := by
        funext x; ring
      rw [hrew, integral_sub h1 h2, integral_const_mul, hK_zero ε hε, mul_zero, sub_zero]
    -- Dominated convergence for ∫ (φ x - φ 0) * K_kernel 1 s ε (e.symm x) as ε → 0+
    let g_1d : ℝ → ℝ := fun x =>
      (Metric.ball (0 : ℝ) 1).indicator (fun z => (max M₁ 0 * C_K) * |z| ^ (1 - s)) x +
      (Metric.ball (0 : ℝ) 1)ᶜ.indicator (fun z => (2 * max M₀ 0 * C_K) * |z| ^ (-s)) x
    have hg_1d : Integrable g_1d volume := by
      have h1_sp := integrableOn_ball_norm_rpow (n := 1) le_rfl (α := s - 1) (by push_cast; linarith) zero_lt_one
      have h1_ind := IntegrableOn.integrable_indicator (h1_sp.const_mul (max M₁ 0 * C_K)) measurableSet_ball
      have h1_R : Integrable ((Metric.ball (0 : ℝ) 1).indicator (fun z => (max M₁ 0 * C_K) * |z| ^ (1 - s))) volume := by
        have h := (hemps.integrable_comp_emb e.symm.toHomeomorph.measurableEmbedding).mpr h1_ind
        refine h.congr ?_
        filter_upwards with x
        dsimp only [Function.comp_def]
        have hmem_iff : e.symm x ∈ Metric.ball (0 : Space 1) 1 ↔ x ∈ Metric.ball (0 : ℝ) 1 := by
          simp only [Metric.mem_ball, dist_zero_right, e.symm.norm_map, Real.norm_eq_abs]
        by_cases hx : x ∈ Metric.ball (0 : ℝ) 1
        · rw [indicator_of_mem (hmem_iff.mpr hx), indicator_of_mem hx, e.symm.norm_map, Real.norm_eq_abs,
            show -(s - 1) = 1 - s by ring]
        · rw [indicator_of_notMem (mt hmem_iff.mp hx), indicator_of_notMem hx]
      have h2_sp := integrableOn_compl_ball_norm_rpow (n := 1) (α := s) (by push_cast; linarith) zero_lt_one
      have h2_ind := IntegrableOn.integrable_indicator (h2_sp.const_mul (2 * max M₀ 0 * C_K)) measurableSet_ball.compl
      have h2_R : Integrable ((Metric.ball (0 : ℝ) 1)ᶜ.indicator (fun z => (2 * max M₀ 0 * C_K) * |z| ^ (-s))) volume := by
        have h := (hemps.integrable_comp_emb e.symm.toHomeomorph.measurableEmbedding).mpr h2_ind
        refine h.congr ?_
        filter_upwards with x
        dsimp only [Function.comp_def]
        have hmem_iff : e.symm x ∈ (Metric.ball (0 : Space 1) 1)ᶜ ↔ x ∈ (Metric.ball (0 : ℝ) 1)ᶜ := by
          simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, e.symm.norm_map, Real.norm_eq_abs]
        by_cases hx : x ∈ (Metric.ball (0 : ℝ) 1)ᶜ
        · rw [indicator_of_mem (hmem_iff.mpr hx), indicator_of_mem hx, e.symm.norm_map, Real.norm_eq_abs]
        · rw [indicator_of_notMem (mt hmem_iff.mp hx), indicator_of_notMem hx]
      exact h1_R.add h2_R
    have hlim_rhs : Tendsto (fun ε : ℝ => ∫ x : ℝ, (φ x - φ 0) * K_kernel 1 s ε (e.symm x))
        (𝓝[>] 0) (𝓝 (OMA.S_mo_397681.coefficient 1 s * ∫ x : ℝ, (φ x - φ 0) / |x| ^ s)) := by
      have heq_target : OMA.S_mo_397681.coefficient 1 s * (∫ x : ℝ, (φ x - φ 0) / |x| ^ s) =
          ∫ x : ℝ, (φ x - φ 0) * (OMA.S_mo_397681.coefficient 1 s / |x| ^ s) := by
        rw [← integral_const_mul]; congr 1; funext x; ring
      rw [heq_target]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence g_1d ?_ ?_ hg_1d ?_
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact ((hφ.continuous.sub continuous_const).aestronglyMeasurable).mul (hK_int ε hε).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
        have hx0 : 0 < |x| := abs_pos.mpr hx
        have hxne : e.symm x ≠ 0 := by
          intro h; have := congrArg e h; simp at this; exact hx this
        have hK := hKbd hε hxne
        rw [e.symm.norm_map, Real.norm_eq_abs] at hK
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hx1 : |x| < 1
        · have hmem : x ∈ Metric.ball (0 : ℝ) 1 := by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
          dsimp only [g_1d]; rw [indicator_of_mem hmem]
          have hpow : |x| * |x| ^ (-s) = |x| ^ (1 - s) := by
            conv_lhs => lhs; rw [← Real.rpow_one |x|]
            rw [← Real.rpow_add hx0, sub_eq_add_neg]
          have h1 : |φ x - φ 0| * |K_kernel 1 s ε (e.symm x)| ≤ (max M₁ 0 * C_K) * |x| ^ (1 - s) := by
            calc
              _ ≤ (max M₁ 0 * |x|) * (C_K * |x| ^ (-s)) :=
                mul_le_mul (hlip x) hK (abs_nonneg _) (by positivity)
              _ = (max M₁ 0 * C_K) * (|x| * |x| ^ (-s)) := by ring
              _ = _ := by rw [hpow]
          have h2nn : 0 ≤ (Metric.ball (0 : ℝ) 1)ᶜ.indicator (fun z => (2 * max M₀ 0 * C_K) * |z| ^ (-s)) x :=
            indicator_nonneg (fun _ _ => by positivity) x
          linarith
        · push Not at hx1
          have hmemc : x ∈ (Metric.ball (0 : ℝ) 1)ᶜ := by
            rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
          dsimp only [g_1d]; rw [indicator_of_mem hmemc]
          have hφb : |φ x - φ 0| ≤ 2 * max M₀ 0 := by
            have h1 : |φ x| ≤ max M₀ 0 := (by simpa [Real.norm_eq_abs] using hM₀ x : |φ x| ≤ M₀).trans (le_max_left M₀ 0)
            have h2 : |φ 0| ≤ max M₀ 0 := (by simpa [Real.norm_eq_abs] using hM₀ 0 : |φ 0| ≤ M₀).trans (le_max_left M₀ 0)
            linarith [abs_sub (φ x) (φ 0)]
          have h2 : |φ x - φ 0| * |K_kernel 1 s ε (e.symm x)| ≤ (2 * max M₀ 0 * C_K) * |x| ^ (-s) := by
            calc
              _ ≤ (2 * max M₀ 0) * (C_K * |x| ^ (-s)) :=
                mul_le_mul hφb hK (abs_nonneg _) (by positivity)
              _ = _ := by ring
          have h1nn : 0 ≤ (Metric.ball (0 : ℝ) 1).indicator (fun z => (max M₁ 0 * C_K) * |z| ^ (1 - s)) x :=
            indicator_nonneg (fun _ _ => by positivity) x
          linarith
      · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
        have hxne : e.symm x ≠ 0 := by
          intro h; have := congrArg e h; simp at this; exact hx this
        have hlim := K_kernel_tendsto 1 le_rfl hs0 hs2 hxne
        rw [e.symm.norm_map, Real.norm_eq_abs] at hlim
        exact hlim.const_mul (φ x - φ 0)
    have hlim_rhs' : Tendsto (fun ε : ℝ => ∫ x : Space 1, L_eps ε x * OMA.S_mo_397681.fractionalLaplacian 1 s ψ x)
        (𝓝[>] 0) (𝓝 (OMA.S_mo_397681.coefficient 1 s * ∫ x : ℝ, (φ x - φ 0) / |x| ^ s)) := by
      refine hlim_rhs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [hpair_R ε hε, hsub_eq ε hε]
    exact tendsto_nhds_unique hlim_lhs hlim_rhs'

end OMA.P_mo_397681

theorem OMA.solution : type_of% @OMA.S_mo_397681.main :=
  ⟨OMA.P_mo_397681.part1_pointwise,
   OMA.P_mo_397681.part2_distributional,
   OMA.P_mo_397681.part3_dim_one⟩
