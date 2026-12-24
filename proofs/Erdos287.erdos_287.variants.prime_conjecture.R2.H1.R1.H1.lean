import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H1_R1
import Mathlib

/-!
# Sixth-root lower sieve

Use the reciprocal of the Euler product before each odd prime as its cost.
The upper and lower inclusion-exclusion sums then have discrete recurrences
whose increments are bounded by the mass differences of the linear-sieve
functions. The asymptotic Euler product converts the cost bound to the required
modulus bound and the dyadic prime number theorem gives the model mass.
-/


/- Analytic prerequisites from the merged proof `Erdos946.erdos_946.variants.heathbrown_lower_bound.R1.H1`. -/

section
theorem Filter.EventuallyEq.iff_eventually {α : Type _} {β : Type _} {l : Filter α} {f g : α → β} : f =ᶠ[l] g ↔ ∀ᶠ (x : α) in l, f x = g x := by rfl

namespace Real

open Filter Asymptotics

theorem inv_log_eq_o_one : (fun x ↦ 1 / log x) =o[atTop] (fun _ ↦ (1:ℝ)) := by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp

end Real

section Issue1584
open MeasureTheory Set Filter Topology

private lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun v : ℝ => Real.log v * Real.exp (-v)) (Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  ·
    have hlog : IntegrableOn (fun v : ℝ => Real.log v) (Ioc 0 1) volume := by
      have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)] at this
    apply Integrable.mono' hlog.norm
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      have h2 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv.1])
      rw [h1]
      nlinarith [abs_nonneg (Real.log v), Real.exp_pos (-v)]
  ·
    have hexp : IntegrableOn (fun v : ℝ => (2 : ℝ) * Real.exp ((-1/2) * v)) (Ioi 1) volume := by
      exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 1).const_mul 2
    apply Integrable.mono' hexp
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      have hv1 : (1 : ℝ) ≤ v := le_of_lt hv
      have hvpos : (0 : ℝ) < v := by linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hlogabs : |Real.log v| = Real.log v :=
        abs_of_nonneg (Real.log_nonneg hv1)
      have hexpabs : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      rw [hlogabs, hexpabs]

      have hlogv : Real.log v ≤ v := (Real.log_le_sub_one_of_pos hvpos).trans (by linarith)

      have hvexp : v ≤ 2 * Real.exp (v/2) := by
        have := Real.add_one_le_exp (v/2)
        nlinarith [Real.exp_pos (v/2)]

      have hstep : Real.log v * Real.exp (-v) ≤ 2 * Real.exp (v/2) * Real.exp (-v) := by
        apply mul_le_mul_of_nonneg_right (hlogv.trans hvexp) (le_of_lt (Real.exp_pos _))
      have heq : 2 * Real.exp (v/2) * Real.exp (-v) = 2 * Real.exp ((-1/2) * v) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      rw [heq] at hstep
      exact hstep

private lemma integral_log_mul_exp_neg_eq_deriv_Gamma :
    ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) = deriv Real.Gamma 1 := by
  set I : ℝ := ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) with hI

  have h1 := Complex.hasDerivAt_GammaIntegral (s := (1 : ℂ)) (by norm_num)

  have hval : (∫ t : ℝ in Ioi 0, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t))))
      = (I : ℂ) := by
    have key : ∀ t : ℝ, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t)))
        = ((Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
      intro t
      rw [sub_self, Complex.cpow_zero, one_mul, Complex.ofReal_mul]
    simp_rw [key]
    rw [integral_complex_ofReal, hI]
  rw [hval] at h1

  have h2 : HasDerivAt Complex.Gamma (I : ℂ) 1 := by
    apply h1.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by norm_num)] with z hz
    exact Complex.Gamma_eq_integral hz

  have h3 := h2.real_of_complex
  have h4 : HasDerivAt Real.Gamma I 1 := by
    have hcongr : (fun x : ℝ => (Complex.Gamma ↑x).re) = Real.Gamma := by
      funext x
      rw [Complex.Gamma_ofReal, Complex.ofReal_re]
    rw [hcongr, Complex.ofReal_re] at h3
    exact h3
  rw [← h4.deriv]

private theorem mul_integ_log_log_eq_aux (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) =
      - Real.log (s - 1) + deriv Real.Gamma 1 := by
  have hs0 : 0 < s - 1 := by linarith
  set f : ℝ → ℝ := fun x => (s - 1) * Real.log x with hf_def
  set f' : ℝ → ℝ := fun x => (s - 1) / x with hf'_def
  set g : ℝ → ℝ := fun u => (Real.log u - Real.log (s - 1)) * Real.exp (-u) with hg_def

  have hf1 : f 1 = 0 := by simp [hf_def]

  have hf_cont : ContinuousOn f (Ici 1) := by
    apply ContinuousOn.mul continuousOn_const
    apply Real.continuousOn_log.mono
    intro x hx
    simp only [mem_Ici] at hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith

  have hft : Tendsto f atTop atTop := by
    apply Filter.Tendsto.const_mul_atTop hs0
    exact Real.tendsto_log_atTop

  have hff' : ∀ x ∈ Ioi (1:ℝ), HasDerivWithinAt f (f' x) (Ioi x) x := by
    intro x hx
    simp only [mem_Ioi] at hx
    have hxne : x ≠ 0 := by linarith
    have := (Real.hasDerivAt_log hxne).const_mul (s - 1)
    have h2 : HasDerivAt f ((s - 1) * x⁻¹) x := this
    have : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
    rw [this] at h2
    exact h2.hasDerivWithinAt

  have hmono : StrictMonoOn f (Ici 1) := by
    intro a ha b hb hab
    simp only [mem_Ici] at ha hb
    apply mul_lt_mul_of_pos_left _ hs0
    exact Real.log_lt_log (by linarith) hab
  have himg_Ioi : f '' Ioi 1 = Ioi 0 := by
    ext y
    simp only [Set.mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 < Real.log x := Real.log_pos hx
      positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_lt_exp_iff.mpr (div_pos hy hs0)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have himg_Ici : f '' Ici 1 = Ici 0 := by
    ext y
    simp only [Set.mem_image, mem_Ici]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 ≤ Real.log x := Real.log_nonneg hx
      rw [hf_def]; positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_le_exp_iff.mpr (div_nonneg hy hs0.le)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp

  have hg_cont : ContinuousOn g (f '' Ioi 1) := by
    rw [himg_Ioi]
    apply ContinuousOn.mul
    · apply ContinuousOn.sub _ continuousOn_const
      apply Real.continuousOn_log.mono
      intro u hu
      simp only [mem_Ioi] at hu
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn

  have hg1 : IntegrableOn g (f '' Ici 1) := by
    rw [himg_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have : g = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [this]
    exact e1.sub e2

  have hg2 : IntegrableOn (fun x => (g ∘ f) x * f' x) (Ici 1) := by

    have hff'_Ici : ∀ x ∈ Ici (1:ℝ), HasDerivWithinAt f (f' x) (Ici 1) x := by
      intro x hx
      simp only [mem_Ici] at hx
      have hxne : x ≠ 0 := by linarith
      have hd : HasDerivAt f ((s - 1) * x⁻¹) x := (Real.hasDerivAt_log hxne).const_mul (s - 1)
      have heq : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
      rw [heq] at hd
      exact hd.hasDerivWithinAt

    have hinj : InjOn f (Ici 1) := hmono.injOn

    have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ici (1:ℝ)) (f := f) (f' := f') measurableSet_Ici hff'_Ici hinj g
    rw [hiff] at hg1

    apply hg1.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with x hx
    simp only [mem_Ici] at hx
    have hxpos : (0:ℝ) < x := by linarith
    have hf'pos : 0 < f' x := by rw [hf'_def]; positivity
    simp only [smul_eq_mul, Function.comp, abs_of_pos hf'pos]
    ring

  have hcov := integral_comp_mul_deriv_Ioi hf_cont hft hff' hg_cont hg1 hg2
  rw [hf1] at hcov

  have hrhs : ∫ u in Ioi (0:ℝ), g u = deriv Real.Gamma 1 - Real.log (s - 1) := by
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have hsplit : (fun u => g u)
        = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [show (∫ u in Ioi (0:ℝ), g u)
        = ∫ u in Ioi (0:ℝ), (Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u))
        from by rw [hsplit]]
    rw [integral_sub e1 e2, integral_log_mul_exp_neg_eq_deriv_Gamma]
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

  have hlhs : ∫ x in Ioi (1:ℝ), (g ∘ f) x * f' x
      = (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) := by
    have hpt : ∀ x ∈ Ioi (1:ℝ), (g ∘ f) x * f' x
        = (s - 1) * (Real.log (Real.log x) * x ^ (-s)) := by
      intro x hx
      simp only [mem_Ioi] at hx
      have hxpos : (0:ℝ) < x := by linarith
      have hlogpos : 0 < Real.log x := Real.log_pos hx
      have hlogne : Real.log x ≠ 0 := ne_of_gt hlogpos
      have hs1ne : s - 1 ≠ 0 := ne_of_gt hs0
      simp only [Function.comp, hf_def, hg_def, hf'_def]

      rw [Real.log_mul hs1ne hlogne]

      have hexp : Real.exp (-((s - 1) * Real.log x)) = x ^ (-(s - 1)) := by
        rw [Real.rpow_def_of_pos hxpos]
        ring_nf
      rw [hexp]

      have hx1 : x ^ (-(s - 1)) * ((s - 1) / x) = (s - 1) * x ^ (-s) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one x]
        rw [show x ^ (-(s - 1)) * ((s - 1) * x ^ (-1 : ℝ))
            = (s - 1) * (x ^ (-(s - 1)) * x ^ (-1 : ℝ)) by ring]
        rw [← Real.rpow_add hxpos]
        ring_nf
      rw [show (Real.log (s - 1) + Real.log (Real.log x) - Real.log (s - 1))
          = Real.log (Real.log x) by ring]
      linear_combination Real.log (Real.log x) * hx1
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  rw [hlhs, hrhs] at hcov
  rw [hcov]
  ring

end Issue1584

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

theorem sum_mangoldt_div_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x := by
    grind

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

theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]

theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun x hx ↦ sum_mangoldt_div_eq_log hx⟩

theorem E₁Λ.bounded : E₁Λ =O[atTop] (fun _ ↦ (1:ℝ)) := by
  simp only [isBigO_iff, norm_eq_abs, norm_one, mul_one,
    eventually_atTop]
  exact ⟨log 4 + 4, 1, fun _ hx ↦ sum_mangoldt_div_eq_log hx⟩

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

private lemma antitoneOn_log_div_sq :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind), deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]

private lemma log_div_sq_nonneg :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)

private lemma log_div_sq_is_deriv :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith

private lemma tendsto_antideriv_log_div_sq :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp

private lemma integrableOn_log_div_sq :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq

private lemma integral_log_div_sq :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq]
  ring_nf

private lemma summable_log_div_sq :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq log_div_sq_nonneg

private lemma sum_log_div_sq_le :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq log_div_sq_nonneg
  _ = _ := by
    exact integral_log_div_sq

theorem E₁.le : E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [sum_log_div_sq_le]
    ring_nf
    rfl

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

theorem sum_log_prime_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]

theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ sum_log_prime_div_eq_log  hx⟩

noncomputable abbrev γ : ℝ := (∫ t in Set.Ioi 2, E₁Λ t / (t * log t^2)) + 1 - log (log 2)

noncomputable abbrev E₂Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ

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

private theorem integrable_E₁Λ_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

private theorem integrable_E₁p_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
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

theorem E₂Λ.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂Λ x = E₁Λ x / log x - ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) := by
  unfold E₂Λ
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field : Λ n / (n * log n) = (Λ n / n) / log n)]
  rw [sum_div_log_eq hx]
  rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, Λ n / n) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁Λ t / (t * log t ^ 2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x / log x + (∫ (x : ℝ) in 2..x, E₁Λ x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁Λ t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁Λ_div_mul_log_sq (by rfl)) (integrable_E₁Λ_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁Λ_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)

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

theorem E₂Λ.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂Λ.eq hx, abs_le']
    constructor
    · grw [E₁Λ.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≥ - 2 / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2) hx)
            (integrable_E₁Λ_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁Λ_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind

theorem E₂Λ.bound : E₂Λ =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6, 2
    intro x hx
    convert E₂Λ.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]

theorem E₂Λ.bound' : E₂Λ =o[atTop] (fun _ ↦ (1:ℝ)) := E₂Λ.bound.trans_isLittleO inv_log_eq_o_one

theorem log_zeta_eq_sum (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = ∑' n, Λ n / (n^s * log n) := by
  have hsc : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs

  have hep := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) hsc
  set S : ℂ := ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) with hS

  have hcpow : ∀ p : Nat.Primes, (p : ℂ) ^ (-(s : ℂ)) = (((p : ℝ) ^ (-s) : ℝ) : ℂ) := by
    intro p
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf

  set z : Nat.Primes → ℝ := fun p => (p : ℝ) ^ (-s) with hz

  have hz_pos : ∀ p : Nat.Primes, 0 < z p := fun p => by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    positivity
  have hz_lt_one : ∀ p : Nat.Primes, z p < 1 := by
    intro p
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    change (p : ℝ) ^ (-s) < 1
    rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
    right
    exact (Real.one_lt_rpow_iff_of_pos (by positivity)).mpr (Or.inl ⟨hp1, by linarith⟩)

  have hterm : ∀ p : Nat.Primes,
      -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) = ((-Real.log (1 - z p) : ℝ) : ℂ) := by
    intro p
    rw [hcpow p]
    have h1z : (0 : ℝ) < 1 - z p := by have := hz_lt_one p; linarith
    rw [show (1 : ℂ) - ((z p : ℝ) : ℂ) = (((1 - z p : ℝ)) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_log h1z.le]
    push_cast; ring

  set Sr : ℝ := ∑' p : Nat.Primes, -Real.log (1 - z p) with hSr
  have hSeq : S = (Sr : ℂ) := by
    rw [hS, hSr, Complex.ofReal_tsum]
    exact tsum_congr hterm
  have hSim : S.im = 0 := by rw [hSeq]; exact Complex.ofReal_im _
  have hSre : S.re = Sr := by rw [hSeq]; exact Complex.ofReal_re _

  have hlog_zeta : Complex.log (riemannZeta (s : ℂ)) = S := by
    rw [← hep, Complex.log_exp (by rw [hSim]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [hSim]; exact Real.pi_pos.le)]

  have hkey : Real.log (riemannZeta (s : ℂ)).re = Sr := by
    have hζim : (riemannZeta (s : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hs
    have hζeq : riemannZeta (s : ℂ) = ((riemannZeta (s : ℂ)).re : ℂ) := by
      apply Complex.ext <;> simp [hζim]
    have : Real.log (riemannZeta (s : ℂ)).re
        = (Complex.log (riemannZeta (s : ℂ))).re := by
      conv_rhs => rw [hζeq]
      rw [Complex.log_ofReal_re]
    rw [this, hlog_zeta, hSre]
  rw [hkey]

  have habs : ∀ p : Nat.Primes, |z p| < 1 := by
    intro p
    rw [abs_of_pos (hz_pos p)]; exact hz_lt_one p
  have htaylor : ∀ p : Nat.Primes,
      HasSum (fun n : ℕ => (z p) ^ (n + 1) / (n + 1)) (-Real.log (1 - z p)) :=
    fun p => hasSum_pow_div_log_of_abs_lt_one (habs p)
  have hSr_double : Sr = ∑' (p : Nat.Primes) (n : ℕ), (z p) ^ (n + 1) / (n + 1) := by
    rw [hSr]
    exact tsum_congr fun p => ((htaylor p).tsum_eq).symm

  have hsummable_z : Summable z := Nat.Primes.summable_rpow.mpr (by linarith)

  have hsummable_prime : Summable (fun p : Nat.Primes => -Real.log (1 - z p)) := by
    have := Real.summable_log_one_add_of_summable hsummable_z.neg
    convert! this.neg using 1

  have hg_nonneg : ∀ pk : Nat.Primes × ℕ, 0 ≤ (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1) := by
    intro pk; positivity [hz_pos pk.1]
  have hsummable_g : Summable (fun pk : Nat.Primes × ℕ => (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1)) := by
    rw [summable_prod_of_nonneg hg_nonneg]
    refine ⟨fun p => (htaylor p).summable, ?_⟩
    refine hsummable_prime.congr (fun p => ?_)
    exact ((htaylor p).tsum_eq).symm

  have hpoint : ∀ (p : Nat.Primes) (n : ℕ),
      Λ ((p : ℕ) ^ (n + 1)) /
        ((((p : ℕ) ^ (n + 1) : ℕ) : ℝ) ^ s * Real.log (((p : ℕ) ^ (n + 1) : ℕ) : ℝ))
      = (z p) ^ (n + 1) / (n + 1) := by
    intro p n
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero n), vonMangoldt_apply_prime p.prop]
    have hcast : (((p : ℕ) ^ (n + 1) : ℕ) : ℝ) = (p : ℝ) ^ (n + 1) := by push_cast; ring
    rw [hcast, Real.log_pow]
    rw [show (z p) ^ (n + 1) = ((p : ℝ) ^ (n + 1)) ^ (-s) by
      rw [hz]; rw [← Real.rpow_natCast ((p : ℝ) ^ (-s)) (n + 1),
        ← Real.rpow_natCast ((p : ℝ)) (n + 1), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]; ring_nf]
    rw [Real.rpow_neg (by positivity)]
    field_simp
    push_cast
    ring

  set F : ℕ → ℝ := fun n => Λ n / ((n : ℝ) ^ s * Real.log n) with hF

  have hsupp : Function.support F ⊆ {n : ℕ | IsPrimePow n} := by
    intro n hn
    rw [Function.mem_support] at hn
    simp only [Set.mem_ofPred_eq]
    by_contra hpp
    apply hn
    simp only [hF, vonMangoldt_eq_zero_iff.mpr hpp, zero_div]

  have hprod_eq : (∑' pk : Nat.Primes × ℕ, (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1))
      = ∑' m : {n : ℕ // IsPrimePow n}, F m.val := by
    rw [← Equiv.tsum_eq Nat.Primes.prodNatEquiv (fun m : {n : ℕ // IsPrimePow n} => F m.val)]
    apply tsum_congr
    intro pk
    rw [Nat.Primes.coe_prodNatEquiv_apply, hF]
    exact (hpoint pk.1 pk.2).symm

  rw [hSr_double, ← hsummable_g.tsum_prod' (fun p => (htaylor p).summable), hprod_eq]
  exact tsum_subtype_eq_of_support_subset hsupp

section
open MeasureTheory Set

namespace LogZetaInteg

private noncomputable def c (d : ℕ) : ℝ := Λ d / (d * Real.log d)

private noncomputable def f (s : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x

@[simp] private lemma c_zero : c 0 = 0 := by simp [c]
@[simp] private lemma c_one : c 1 = 0 := by simp [c, vonMangoldt_apply_one]

private lemma c_nonneg (d : ℕ) : 0 ≤ c d := by
  unfold c
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  · apply div_nonneg vonMangoldt_nonneg
    have : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
    have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity

private lemma summable_log_rpow_div_rpow (a : ℝ) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (Real.log n) ^ a / (n:ℝ) ^ s) := by
  have hε : (0:ℝ) < (s - 1) / 2 := by linarith
  refine summable_of_isBigO_nat (g := fun n : ℕ => (n:ℝ) ^ ((s - 1) / 2 - s)) ?_ ?_
  · rw [Real.summable_nat_rpow]; linarith
  · have ho : (fun x : ℝ => (Real.log x) ^ a) =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2)) :=
      (isLittleO_log_rpow_rpow_atTop a hε).isBigO
    have hmul : (fun x : ℝ => (Real.log x) ^ a / x ^ s)
        =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s) := by
      simpa only [div_eq_mul_inv] using ho.mul (isBigO_refl (fun x : ℝ => (x ^ s)⁻¹) atTop)
    have heq : (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s)
        =ᶠ[atTop] (fun x : ℝ => x ^ ((s - 1) / 2 - s)) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
    exact (hmul.trans_eventuallyEq heq).natCast_atTop

private lemma summable_vonMangoldt_div_rpow (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => (Λ n : ℝ) / (n:ℝ) ^ s) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg vonMangoldt_nonneg (by positivity)) ?_
    (summable_log_rpow_div_rpow 1 hs)
  intro n
  rw [Real.rpow_one]
  gcongr
  exact vonMangoldt_le_log

private lemma summable_c_term (s : ℝ) (hs : 1 < s) :
    Summable (fun d : ℕ => c d * ((d:ℝ) ^ (1 - s) / (s - 1))) := by
  have hs1 : (0:ℝ) < s - 1 := by linarith
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)

  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((summable_vonMangoldt_div_rpow s hs).mul_left (1 / (Real.log 2 * (s - 1))))
  ·
    refine mul_nonneg (c_nonneg d) (div_nonneg ?_ hs1.le)
    rcases eq_or_ne (d:ℝ) 0 with hd | hd
    · rw [hd, Real.zero_rpow (by linarith : (1 - s) ≠ 0)]
    · positivity
  ·
    rcases lt_or_ge d 2 with hd | hd
    · have hc : c d = 0 := by interval_cases d <;> simp
      rw [hc, zero_mul]
      exact mul_nonneg (by positivity) (div_nonneg vonMangoldt_nonneg (by positivity))
    · have hd2 : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      have hd0 : (0:ℝ) < (d:ℝ) := by linarith
      have hlogge : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd2
      have hds : (0:ℝ) < (d:ℝ) ^ s := Real.rpow_pos_of_pos hd0 s
      have hkey : c d * ((d:ℝ) ^ (1 - s) / (s - 1)) = Λ d / ((d:ℝ) ^ s * Real.log d * (s - 1)) := by
        unfold c
        rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hd0, Real.rpow_one, Real.rpow_neg hd0.le]
        field_simp

      have hcb : (d:ℝ) ^ s * Real.log 2 * (s - 1) ≤ (d:ℝ) ^ s * Real.log d * (s - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogge hds.le) hs1.le
      rw [hkey, show (1 / (Real.log 2 * (s - 1))) * ((Λ d : ℝ) / (d:ℝ) ^ s)
          = Λ d / ((d:ℝ) ^ s * Real.log 2 * (s - 1)) from by field_simp]
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) hcb

theorem log_zeta_eq_integ_aux (s : ℝ) (hs : 1 < s) :
    Real.log (riemannZeta (s:ℂ)).re =
      (s - 1) * ∫ x in Set.Ioi 1, (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) := by
  rw [Mertens.log_zeta_eq_sum s hs]
  symm
  have hstep1 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s)
        = (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, c d) * x ^ (-s) := by
    intro x hx
    simp only [Mertens.E₂Λ, c]
    ring
  have hstep2 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) = ∑' d : ℕ, f s d x := by
    intro x hx
    rw [hstep1 x hx]
    simp only [f]
    rw [Finset.sum_mul]
    have hx0 : (0:ℝ) ≤ x := by have := hx; simp only [Set.mem_Ioi] at this; linarith
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊) ?_]
    · apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_Ioc] at hd
      have hdx : (d:ℝ) ≤ x := by
        rw [← Nat.le_floor_iff hx0]; exact hd.2
      rw [Set.indicator_of_mem (by simpa using hdx)]
    · intro d hd
      simp only [Finset.mem_Ioc, not_and, not_le] at hd
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · subst hd0; simp
      · have hfloor : ⌊x⌋₊ < d := hd hd0
        have hdx : x < (d:ℝ) := by
          rw [← Nat.floor_lt hx0]; exact hfloor
        rw [Set.indicator_of_notMem (by simpa using not_le.mpr hdx)]
        ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hstep2]
  have hperterm : ∀ d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0; simp [f]
    simp only [f]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_indicator measurableSet_Ici]
    congr 1
    have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd0
    have hdR0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    set A : Set ℝ := Set.Ioi (1:ℝ) ∩ Set.Ici (d:ℝ) with hA
    have hae : A =ᵐ[volume] Set.Ioi (d:ℝ) := by
      have h1 : A =ᵐ[volume] (Set.Ici (1:ℝ) ∩ Set.Ici (d:ℝ) : Set ℝ) :=
        MeasureTheory.ae_eq_set_inter MeasureTheory.Ioi_ae_eq_Ici (ae_eq_refl _)
      rw [Set.Ici_inter_Ici, max_eq_right hdR] at h1
      exact h1.trans MeasureTheory.Ioi_ae_eq_Ici.symm
    rw [MeasureTheory.setIntegral_congr_set hae]
    rw [integral_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) hdR0,
      show (-s + 1 : ℝ) = 1 - s by ring]
    have hs1 : (1 - s) ≠ 0 := by linarith
    have hs2 : (s - 1) ≠ 0 := by linarith
    field_simp
    ring
  have hint : ∀ d : ℕ, MeasureTheory.IntegrableOn (f s d) (Set.Ioi (1:ℝ)) := by
    intro d
    unfold f
    apply MeasureTheory.Integrable.const_mul
    rw [show MeasureTheory.Integrable ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
        (volume.restrict (Set.Ioi (1:ℝ)))
      ↔ MeasureTheory.IntegrableOn ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
          (Set.Ioi (1:ℝ)) volume from Iff.rfl,
      MeasureTheory.integrableOn_indicator_iff measurableSet_Ici]
    apply MeasureTheory.IntegrableOn.mono_set
      (integrableOn_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) (by norm_num : (0:ℝ) < 1/2))
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi] at hx ⊢
    linarith [hx.2]
  have hnorm_int : ∀ d : ℕ,
      ∫ x in Set.Ioi (1:ℝ), ‖f s d x‖ = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rw [← hperterm d]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hfnn : 0 ≤ f s d x := by
      simp only [f]
      apply mul_nonneg (c_nonneg d)
      by_cases hxd : (d:ℝ) ≤ x
      · rw [Set.indicator_of_mem (by simpa using hxd)]
        exact le_of_lt (Real.rpow_pos_of_pos (by linarith) _)
      · rw [Set.indicator_of_notMem (by simpa using hxd)]
    change ‖f s d x‖ = f s d x
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
  have hinterchange : ∫ x in Set.Ioi (1:ℝ), ∑' d : ℕ, f s d x
      = ∑' d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x := by
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm hint ?_).symm
    apply (summable_c_term s hs).congr
    intro d
    exact (hnorm_int d).symm
  rw [hinterchange]
  simp_rw [hperterm]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro d
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0; simp
  · have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    have hsub : (d:ℝ) ^ (1 - s) = (d:ℝ) ^ (-s) * (d:ℝ) := by
      rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hdR, Real.rpow_one]
    have hs1 : s - 1 ≠ 0 := by linarith
    have hneg : (d:ℝ) ^ (-s) = ((d:ℝ) ^ s)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hdR)]
    unfold c
    rw [hsub, hneg]
    field_simp

end LogZetaInteg
end

private theorem log_zeta_eq_integ (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = (s - 1) * ∫ x in .Ioi 1, (log (log x) + γ + E₂Λ x) * x^(-s) :=
  LogZetaInteg.log_zeta_eq_integ_aux s hs

private theorem mul_integ_log_log_eq (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in .Ioi 1, log (log x) * x^(-s) = - log (s - 1) + deriv Gamma 1 :=
  mul_integ_log_log_eq_aux s hs

private theorem mul_integ_gamma_eq (s) (hs : 1 < s) : (s - 1) * ∫ x in .Ioi 1, γ * x^(-s) = γ := by
  rw [MeasureTheory.integral_const_mul γ (· ^ (-s)), @integral_Ioi_rpow_of_lt (-s), one_rpow] <;>
    grind

private theorem integrableOn_Ioi_mul_rpow_neg_of_abs_le
    {c B a s : ℝ} (hc : 0 < c) (has : a + 1 < s) {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ x ∈ Set.Ioi c, |f x| ≤ B * x ^ a) :
    MeasureTheory.IntegrableOn (fun x => f x * x ^ (-s)) (Set.Ioi c) := by
  have hg : MeasureTheory.IntegrableOn (fun x => B * x ^ (a - s)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : a - s < -1) hc).const_mul B
  refine MeasureTheory.Integrable.mono' hg
    (hf.mul (measurable_id.pow_const (-s))).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : (0:ℝ) < x := hc.trans hx
  have hxs : (0:ℝ) < x ^ (-s) := Real.rpow_pos_of_pos hxpos _
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos hxs]
  calc |f x| * x ^ (-s) ≤ B * x ^ a * x ^ (-s) :=
        mul_le_mul_of_nonneg_right (hbound x hx) hxs.le
    _ = B * x ^ (a - s) := by rw [mul_assoc, ← Real.rpow_add hxpos, sub_eq_add_neg]

private theorem integrableOn_log_log_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => log (log x) * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ) ≤ 2)]
  apply MeasureTheory.IntegrableOn.union
  ·
    have hll : MeasureTheory.IntegrableOn (fun x => log (log x)) (Set.Ioc 1 2) := by
      have h : IntervalIntegrable (log ∘ log) MeasureTheory.volume 1 2 := by
        apply MeromorphicOn.intervalIntegrable_log
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
        exact (analyticAt_log (by linarith [hx.1] : 0 < x)).meromorphicAt
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h
    have hmul : MeasureTheory.IntegrableOn (fun x => x ^ (-s) * log (log x)) (Set.Ioc 1 2) := by
      apply hll.bdd_mul (c := 1)
      · fun_prop
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1] : (0:ℝ) ≤ x) _)]
        calc x ^ (-s) ≤ (1:ℝ) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1.le (by linarith)
          _ = 1 := Real.one_rpow _
    simpa [mul_comm] using hmul
  ·
    set ε := (s - 1) / 2 with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := ε) (B := 1 / ε + |log (log 2)|)
      (by norm_num) (by rw [hε]; linarith) (Real.measurable_log.comp Real.measurable_log) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hx1 : (1:ℝ) ≤ x ^ ε := Real.one_le_rpow (by linarith) hεpos.le
    have hlogx : 0 < log x := Real.log_pos (by linarith)
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hmono : log 2 ≤ log x := Real.log_le_log (by norm_num) (by linarith)
    have hub : log (log x) ≤ x ^ ε / ε :=
      calc log (log x) ≤ log x := (Real.log_le_sub_one_of_pos hlogx).trans (by linarith)
        _ ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hεpos
    have hlb : log (log 2) ≤ log (log x) := Real.log_le_log hlog2 hmono
    have hxε : 0 ≤ x ^ ε / ε := by positivity
    calc |log (log x)| ≤ x ^ ε / ε + |log (log 2)| := by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (log (log 2))],
            by linarith [abs_nonneg (log (log 2))]⟩
      _ ≤ (1 / ε + |log (log 2)|) * x ^ ε := by
          have h2 : |log (log 2)| ≤ |log (log 2)| * x ^ ε := le_mul_of_one_le_right (abs_nonneg _) hx1
          have h1 : x ^ ε / ε = 1 / ε * x ^ ε := by ring
          rw [add_mul]; linarith

private theorem integrableOn_γ_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => γ * x ^ (-s)) (Set.Ioi 1) := by
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) one_pos).const_mul γ

private theorem integrableOn_E₂Λ_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => E₂Λ x * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioo_union_Ici_eq_Ioi (by norm_num : (1:ℝ) < 2)]
  apply MeasureTheory.IntegrableOn.union
  ·
    have hsub : Set.Ioo (1:ℝ) 2 ⊆ Set.Ioi 1 := fun x hx => hx.1
    have h1 := (integrableOn_γ_mul_rpow s hs).mono_set hsub
    have h2 := (integrableOn_log_log_mul_rpow s hs).mono_set hsub
    have hb : MeasureTheory.IntegrableOn
        (fun x => -(log (log x) * x ^ (-s)) - γ * x ^ (-s)) (Set.Ioo 1 2) :=
      h2.neg.sub h1
    apply hb.congr_fun _ measurableSet_Ioo
    intro x hx
    simp only [Set.mem_Ioo] at hx
    have hfloor : ⌊ x ⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      exact ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
    have hsum : (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / ((d:ℝ) * log d)) = 0 := by rw [hfloor]; norm_num
    change -(log (log x) * x ^ (-s)) - γ * x ^ (-s)
        = (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ) * x ^ (-s)
    rw [hsum]; ring
  ·
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := 0) (B := (log 4 + 6) / log 2)
      (by norm_num) (by linarith) (by fun_prop) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hc : 0 ≤ log 4 + 6 := by positivity
    rw [Real.rpow_zero, mul_one]
    have hb2 : (log 4 + 6) / log x ≤ (log 4 + 6) / log 2 :=
      div_le_div_of_nonneg_left hc hlog2 (Real.log_le_log (by norm_num) (le_of_lt hx))
    exact (E₂Λ.abs_le (le_of_lt hx)).trans hb2

private theorem log_zeta_eq (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = - log (s - 1) + deriv Gamma 1 + γ + (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x^(-s) := by

  rw [log_zeta_eq_integ s hs]

  have key : (∫ x in Set.Ioi 1, (log (log x) + γ + E₂Λ x) * x ^ (-s))
      = (∫ x in Set.Ioi 1, log (log x) * x ^ (-s))
        + (∫ x in Set.Ioi 1, γ * x ^ (-s))
        + (∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)) := by
    rw [← MeasureTheory.integral_add (integrableOn_log_log_mul_rpow s hs)
      (integrableOn_γ_mul_rpow s hs)]
    rw [← MeasureTheory.integral_add (f := fun x => log (log x) * x ^ (-s) + γ * x ^ (-s))
      (g := fun x => E₂Λ x * x ^ (-s))
      ((integrableOn_log_log_mul_rpow s hs).add (integrableOn_γ_mul_rpow s hs))
      (integrableOn_E₂Λ_mul_rpow s hs)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x _
    ring

  rw [key, mul_add, mul_add, mul_integ_log_log_eq s hs, mul_integ_gamma_eq s hs]

private lemma zeta_pole_mul_re_tendsto_one :
    Filter.Tendsto (fun s : ℝ => (s - 1) * (riemannZeta (s : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  have hofReal :
      Filter.Tendsto (fun s : ℝ => (s : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
        (nhdsWithin (1 : ℂ) ({1} : Set ℂ)ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_compl_singleton_iff.mpr (by
        norm_num
        exact ne_of_gt (Set.mem_Ioi.mp hs))
  have hcomplex :
      Filter.Tendsto (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta (s : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    riemannZeta_residue_one.comp hofReal
  have hreal :
      Filter.Tendsto
        (fun s : ℝ => (((s : ℂ) - 1) * riemannZeta (s : ℂ)).re)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 : ℝ)) :=
    (Complex.continuous_re.tendsto (1 : ℂ)).comp hcomplex
  simpa [Complex.ofReal_sub, Complex.ofReal_mul] using hreal

private theorem log_zeta_limit :
    Filter.Tendsto
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hlog :
      Filter.Tendsto
        (fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log 1)) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
      zeta_pole_mul_re_tendsto_one
  have hEq :
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
        =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos : 0 < s - 1 := sub_pos.mpr (Set.mem_Ioi.mp hs)
    have hzpos : 0 < (riemannZeta (s : ℂ)).re :=
      riemannZeta_re_pos_of_one_lt (Set.mem_Ioi.mp hs)
    rw [Real.log_mul hspos.ne' hzpos.ne']
    ring
  simpa using hlog.congr' (hEq.mono fun s hs => hs.symm)

section
open MeasureTheory Set

private lemma measurable_E₂Λ : Measurable E₂Λ := by fun_prop

private lemma E₂Λ_eq_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    E₂Λ x = - log (log x) - γ := by
  obtain ⟨h1, h2⟩ := hx
  have hf : ⌊x⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
  unfold E₂Λ
  rw [hf]
  simp

private lemma abs_E₂Λ_le_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    |E₂Λ x| ≤ |log (x - 1)| + log 2 + |γ| := by
  obtain ⟨hx1, hx2⟩ := hx
  have hloglog : |log (log x)| ≤ |log (x - 1)| + log 2 := by
    have hxpos : (0:ℝ) < x := by linarith
    have hlogx_pos : 0 < log x := Real.log_pos hx1
    have hxm1 : 0 < x - 1 := by linarith
    have hub : log x ≤ x - 1 := by have := Real.log_le_sub_one_of_pos hxpos; linarith
    have hlb2 : (x - 1) / 2 ≤ log x := by
      have h := Real.log_le_sub_one_of_pos (x := 1 / x) (by positivity)
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one] at h
      simp only [zero_sub] at h
      have h12 : (x - 1) / 2 ≤ 1 - 1 / x := by
        rw [← sub_nonneg]
        have e : (1 - 1 / x) - (x - 1) / 2 = (3 * x - 2 - x ^ 2) / (2 * x) := by field_simp; ring
        rw [e]; exact div_nonneg (by nlinarith [hx1, hx2]) (by positivity)
      linarith
    have hupper : log (log x) ≤ log (x - 1) := Real.log_le_log hlogx_pos hub
    have hlower : log (x - 1) - log 2 ≤ log (log x) := by
      have := Real.log_le_log (show (0:ℝ) < (x - 1) / 2 by positivity) hlb2
      rwa [Real.log_div (by linarith) (by norm_num)] at this
    have h2 : (0:ℝ) ≤ log 2 := Real.log_nonneg (by norm_num)
    rw [abs_le]
    exact ⟨by have := neg_abs_le (log (x - 1)); linarith,
          by have := le_abs_self (log (x - 1)); linarith⟩
  rw [E₂Λ_eq_on_Ioo ⟨hx1, hx2⟩]
  have htri : |(- log (log x) - γ)| ≤ |log (log x)| + |γ| := by
    have h := abs_sub (-log (log x)) γ
    rwa [abs_neg] at h
  linarith

private lemma abs_E₂Λ_le_const {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log 2 :=
  (E₂Λ.abs_le hx).trans <| div_le_div_of_nonneg_left (by positivity)
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)

private lemma integrableOn_log_sub_one_bound :
    IntegrableOn (fun x => |log (x - 1)| + log 2 + |γ|) (Set.Ioo 1 2) volume := by
  have hlog : IntegrableOn (fun x => |log (x - 1)|) (Set.Ioo 1 2) volume := by
    have h0 : IntervalIntegrable (fun x => log x) volume 0 1 :=
      intervalIntegral.intervalIntegrable_log'
    have h1 : IntervalIntegrable (fun x => log (x - 1)) volume (0 + 1) (1 + 1) :=
      h0.comp_sub_right 1
    norm_num at h1
    exact (h1.1.mono_set Set.Ioo_subset_Ioc_self).abs
  have hc : IntegrableOn (fun _ : ℝ => log 2 + |γ|) (Set.Ioo (1 : ℝ) 2) volume :=
    integrableOn_const (measure_Ioo_lt_top).ne (by finiteness)
  have hsum : IntegrableOn (fun x => |log (x - 1)| + (log 2 + |γ|)) (Set.Ioo 1 2) volume :=
    hlog.add hc
  exact hsum.congr_fun (fun x _ => by ring) measurableSet_Ioo

private lemma integrableOn_E₂Λ_Ioo {X : ℝ} (_hX : 2 ≤ X) :
    IntegrableOn E₂Λ (Set.Ioo 1 X) volume := by
  have hsub : Set.Ioo (1 : ℝ) X ⊆ Set.Ioo 1 2 ∪ Set.Icc 2 X := by
    intro x hx; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Icc] at *
    rcases lt_or_ge x 2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2.le⟩
  apply IntegrableOn.mono_set _ hsub
  apply IntegrableOn.union
  · have hg := integrableOn_log_sub_one_bound
    refine Integrable.mono' hg measurable_E₂Λ.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_on_Ioo hx
  · refine Integrable.mono' (g := fun _ => (log 4 + 6) / log 2) ?_
      measurable_E₂Λ.aestronglyMeasurable ?_
    · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by finiteness)
    · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_const hx.1

private lemma sub_one_mul_integral_E₂Λ_tendsto :
    Filter.Tendsto (fun s : ℝ => (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε

  obtain ⟨X₀, hX₀⟩ : ∃ X, ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := by
    have := E₂Λ.bound'.def (by positivity : (0:ℝ) < ε / 2)
    simp only [Real.norm_eq_abs, abs_one, mul_one] at this
    rw [Filter.eventually_atTop] at this; exact this
  set X := max X₀ 2 with hXdef
  have hX2 : 2 ≤ X := le_max_right _ _
  have hXge : ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := fun x hx => hX₀ x (le_trans (le_max_left _ _) hx)

  set B := ∫ x in Set.Ioo 1 X, |E₂Λ x| with hBdef
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo (fun x _ => abs_nonneg _)
  refine ⟨min 1 (ε / 2 / (B + 1)), by positivity, ?_⟩
  intro s hs hdist
  simp only [Set.mem_Ioi] at hs
  rw [Real.dist_eq] at hdist
  have hs1 : s - 1 < min 1 (ε / 2 / (B + 1)) := by
    rw [abs_of_pos (by linarith)] at hdist; exact hdist
  have hsm1 : 0 < s - 1 := by linarith

  have hintAbs : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi 1) volume := by
    have h2 : IntegrableOn (fun x => |E₂Λ x * x ^ (-s)|) (Set.Ioi 1) volume :=
      (integrableOn_E₂Λ_mul_rpow s hs).abs
    refine h2.congr_fun ?_ measurableSet_Ioi
    intro x hx; simp only [Set.mem_Ioi] at hx
    change |E₂Λ x * x ^ (-s)| = |E₂Λ x| * x ^ (-s)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hintAbsIoc : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioc 1 X) volume :=
    hintAbs.mono_set Set.Ioc_subset_Ioi_self
  have hintAbsIoiX : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi X) volume :=
    hintAbs.mono_set (Set.Ioi_subset_Ioi (by linarith))

  have hsplit : ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) =
      (∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s)) + ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) := by
    have hu : Set.Ioi (1:ℝ) = Set.Ioc 1 X ∪ Set.Ioi X :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hu, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_left))
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_right))]

  have hp1 : ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ B := by
    rw [hBdef]
    have ha : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioo 1 X) volume := (integrableOn_E₂Λ_Ioo hX2).abs
    have habsIoc : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioc 1 X) volume :=
      ha.congr_set_ae (Ioo_ae_eq_Ioc).symm
    rw [← integral_Ioc_eq_integral_Ioo]
    apply setIntegral_mono_on hintAbsIoc habsIoc measurableSet_Ioc
    intro x hx
    have hx1 : (1:ℝ) ≤ x := by have := hx.1; linarith
    have hle1 : x ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    calc |E₂Λ x| * x ^ (-s) ≤ |E₂Λ x| * 1 := by gcongr
      _ = |E₂Λ x| := mul_one _

  have hp2 : ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ (ε / 2) * (X ^ (1 - s) / (s - 1)) := by
    have hrpow_int : IntegrableOn (fun x : ℝ => x ^ (-s)) (Set.Ioi X) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X)
    have hval : ∫ x in Set.Ioi X, x ^ (-s) = X ^ (1 - s) / (s - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X),
        show -s + 1 = 1 - s by ring, show (1:ℝ) - s = -(s - 1) by ring]
      rw [div_neg, neg_div, neg_neg]
    rw [← hval, ← integral_const_mul]
    apply setIntegral_mono_on hintAbsIoiX (hrpow_int.const_mul (ε / 2)) measurableSet_Ioi
    intro x hx
    have hxpos : (0:ℝ) < x := by simp only [Set.mem_Ioi] at hx; linarith
    have hnn : 0 ≤ x ^ (-s) := Real.rpow_nonneg hxpos.le _
    have hb : |E₂Λ x| ≤ ε / 2 := hXge x (by simp only [Set.mem_Ioi] at hx; linarith)
    gcongr
  have hXpow : X ^ (1 - s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)

  have hbound : (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B + ε / 2 := by
    rw [hsplit, mul_add]
    have ht2 : (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ ε / 2 := by
      calc (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s)
          ≤ (s - 1) * ((ε / 2) * (X ^ (1 - s) / (s - 1))) :=
            mul_le_mul_of_nonneg_left hp2 hsm1.le
        _ = (ε / 2) * X ^ (1 - s) := by
              have hne : s - 1 ≠ 0 := by linarith
              field_simp
        _ ≤ (ε / 2) * 1 := by gcongr
        _ = ε / 2 := mul_one _
    have ht1 : (s - 1) * ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B :=
      mul_le_mul_of_nonneg_left hp1 hsm1.le
    linarith

  have habs_le : |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := by
    rw [abs_mul, abs_of_pos hsm1]
    gcongr
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [Set.mem_Ioi] at hx
    change ‖E₂Λ x * x ^ (-s)‖ = |E₂Λ x| * x ^ (-s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  rw [Real.dist_eq, sub_zero]

  have hfin : (s - 1) * B + ε / 2 < ε := by
    have hlt : s - 1 < ε / 2 / (B + 1) := lt_of_lt_of_le hs1 (min_le_right _ _)
    have hBp : 0 < B + 1 := by linarith
    have h1 : (s - 1) * B ≤ (s - 1) * (B + 1) := by nlinarith
    have h2 : (s - 1) * (B + 1) < (ε / 2 / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hlt hBp
    have h3 : (ε / 2 / (B + 1)) * (B + 1) = ε / 2 := by field_simp
    linarith
  calc |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := habs_le
    _ ≤ (s - 1) * B + ε / 2 := hbound
    _ < ε := hfin

end

theorem deriv_gamma_add_γ_eq_zero : deriv Gamma 1 + γ = 0 := by

  have key : ∀ s : ℝ, 1 < s →
      (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s) = deriv Gamma 1 + γ := by
    intro s hs
    have h := log_zeta_eq s hs
    linarith

  have hconst : Filter.Tendsto
      (fun s : ℝ => (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (deriv Gamma 1 + γ)) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (key s hs).symm

  have hlim := log_zeta_limit.sub sub_one_mul_integral_E₂Λ_tendsto
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique hconst hlim

theorem γ.eq_eulerMascheroni : γ = eulerMascheroniConstant := by
  linarith [Real.eulerMascheroniConstant_eq_neg_deriv, deriv_gamma_add_γ_eq_zero]

noncomputable def M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)

theorem M.le : M ≤ (log 4 + 4) / log 2 + 1 - log (log 2) := calc
    _ ≤ (∫ t in Set.Ioi 2, (log 4 + 4) / (t * log t^2)) + 1 - log (log 2) := by
      unfold M; gcongr with x hx
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.le (by linarith)
    _ = _ := by rw [integ_div_mul_log_sq _ (by norm_num)]

theorem M.ge : M ≥ (-2 - E₁) / log 2 + 1 - log (log 2) := calc
    _ ≥ (∫ t in Set.Ioi 2, (-2 - E₁) / (t * log t^2)) + 1 - log (log 2) := by
      unfold M; gcongr with x hx
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.ge (by linarith)
    _ = _ := by rw [integ_div_mul_log_sq _ (by norm_num)]

noncomputable abbrev E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M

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

lemma HasSum_log_one_sub_one_div_prime {p : ℕ} (hp : p.Prime) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) / (( n + 1) * p ^ (n + 1))) (log (1 - 1 / p)) := by
  convert! Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 / p) _|>.neg using 1
  · ext
    rw [div_pow, one_pow, div_div]
    ring
  · ring
  · simp only [one_div, abs_inv, Nat.abs_cast]
    exact inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt)

lemma E₂Λ_sub_E₂p_tendsto :
    Tendsto (E₂Λ - E₂p) atTop (nhds 0) := by
  exact isLittleO_one_iff ℝ|>.mp <| E₂Λ.bound'.sub E₂p.bound'

noncomputable abbrev M_eq_f (n : ℕ) :=
    if ¬n.Prime then Λ n /(n * log n) else 0

lemma E₂Λ_sub_E₂p_eq (x : ℝ) :
    E₂Λ x - E₂p x = ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n - (γ - M) := by
  calc
  _ = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / (n * log n) - ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p - (γ - M) := by ring
  _ = _ := by
    rw [sum_filter, ← sum_sub_distrib]
    congr
    ext n
    split_ifs with hn
    · rw [vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · ring

lemma M_eq_f.sum_tendsto :
    Tendsto (fun (x : ℝ) ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n) atTop (nhds (γ - M)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  convert E₂Λ_sub_E₂p_tendsto using 1
  ext
  rw [← E₂Λ_sub_E₂p_eq]
  simp

lemma M_eq_f.sum_tendsto' :
    Tendsto (fun (N : ℕ) ↦ ∑ n ∈ range N, M_eq_f n) atTop (nhds (γ - M)) := by
  have : Tendsto (fun (N : ℕ) ↦ (∑ n ∈ Ioc 0 ⌊(N : ℝ)⌋₊, M_eq_f n)) atTop (nhds (γ - M)) := M_eq_f.sum_tendsto.comp tendsto_natCast_atTop_atTop
  simp_rw [Nat.floor_natCast] at this
  apply (this.comp (tendsto_sub_atTop_nat 1)).congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  rw [Nat.range_eq_Icc_zero_sub_one, ← add_sum_Ioc_eq_sum_Icc] <;> grind

lemma M_eq_f.HasSum :
    HasSum M_eq_f (γ - M) := by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) _|>.mpr M_eq_f.sum_tendsto'
  unfold M_eq_f
  split_ifs with hn
  · rfl
  · exact div_nonneg vonMangoldt_nonneg (by positivity)

lemma M_eq_f.sum_primes :
    ∑' (p : Nat.Primes), M_eq_f p = 0 := by
  convert! tsum_zero with p
  grind

lemma tsum_primes_eq_tsum_ite (f : ℕ → ℝ) :
    ∑' (n : Nat.Primes), f n = ∑' (n : ℕ), if n.Prime then f n else 0 := by
  convert! _root_.tsum_subtype Nat.Prime f using 2
  ext
  simp [Set.indicator]
  congr

lemma tsum_M_eq_f_eq_tsum :
    -∑' (n : ℕ), M_eq_f n = ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers M_eq_f.HasSum.summable
    (fun n hn ↦ (by simp_all [vonMangoldt_ne_zero_iff])), M_eq_f.sum_primes, zero_add,
    tsum_primes_eq_tsum_ite (fun p ↦ ∑' (k : ℕ), M_eq_f (p ^ (k + 2))), ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · rw [← HasSum_log_one_sub_one_div_prime hn|>.tsum_eq, HasSum_log_one_sub_one_div_prime hn|>.summable.tsum_eq_zero_add]
    simp only [ite_not, Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_ofNat, CharP.cast_eq_zero,
      zero_add, pow_one, one_mul, Nat.cast_one, one_div]
    trans -∑' (k : ℕ), (1 : ℝ) / ((k + 2) * n ^ (k + 2))
    · congr
      ext k
      have : ¬(Nat.Prime (n ^ (k + 2))) := by exact Nat.Prime.not_prime_pow (by grind)
      simp only [this, ↓reduceIte, one_div, mul_inv_rev]
      rw [vonMangoldt_apply_pow (by grind), vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · rw [← tsum_neg]
      ring_nf
      congr
      ext
      ring_nf
  · ring

theorem M.eq : M = γ + ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [← tsum_M_eq_f_eq_tsum, M_eq_f.HasSum.tsum_eq]
  ring

noncomputable def E₃ (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, log (1 - (1:ℝ) / p) + log (log x) + eulerMascheroniConstant

theorem prod_one_minus_div_prime_eq {x : ℝ} (hx : 1 < x) :
    ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 - (1 : ℝ) / p) =
      exp (-eulerMascheroniConstant) * exp (E₃ x) / log x := by
  have hlog : 0 < log x := log_pos hx
  have hpos : ∀ {p : ℕ}, p.Prime → (0 : ℝ) < 1 - 1 / p := fun {p} hp ↦ by
    have : (2 : ℝ) ≤ p := mod_cast hp.two_le
    grind [one_div_le_one_div_of_le two_pos this]
  rw [E₃, exp_add, exp_add, exp_sum, exp_log hlog, exp_neg,
    prod_congr rfl fun p hp ↦ exp_log (hpos (mem_filter.mp hp).2)]
  field_simp

noncomputable abbrev M_eq_summand (p : ℕ) := if p.Prime then log (1 - 1 / p) + 1 / p else 0

lemma M_eq_summand_bound (n : ℕ) :
    |M_eq_summand n| ≤ 2 / n ^ 2 := by
  unfold M_eq_summand
  split_ifs with h
  · trans 1 / n ^ 2 / (1 - 1 / n)
    · convert abs_log_sub_add_sum_range_le (x := 1 / n) _ 1 using 1
      · rw [add_comm]
        simp
      · rw [abs_of_nonneg (by simp)]
        ring
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast h.one_lt)
    rw [(by ring : (2 : ℝ) / n ^ 2 = 1 / n ^ 2 / (1 / 2))]
    gcongr
    suffices (1 : ℝ) / n ≤ 1 / 2 by linarith
    gcongr
    exact_mod_cast h.two_le
  · rw [abs_zero]
    positivity

lemma M_eq_summable : Summable M_eq_summand := by
  apply Summable.of_abs
  exact Summable.of_nonneg_of_le (by simp) M_eq_summand_bound (Summable.const_div (by simp) _)

lemma tsum_M_eq_summand_eq :
    ∑' (n : ℕ), M_eq_summand n = M - γ := by
  rw [M.eq]
  grind

lemma sum_one_div_sq_le {N : ℝ} (hN : 1 ≤ N) :
    ∑' (n : ℕ), (1 : ℝ) / (n + N) ^ 2 ≤ 2 / N := by
  grw [AntitoneOn.tsum_le_integral (f := (fun t ↦ 1 / (t + N) ^ 2))]
  · have hd : ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ -1 / (t + N)) (1 / (x + N) ^ 2) x := by
      intro t ht
      convert! HasDerivAt.fun_div (d' := (1 : ℝ)) (hasDerivAt_const ..) _ _ using 1
      · ring
      · simpa using hasDerivAt_id' t
      · simp at ht
        linarith
    have lim : Tendsto (fun t ↦ -1 / (t + N)) atTop (nhds 0) := by
      exact (tendsto_atTop_add_const_right atTop N tendsto_id).const_div_atTop _
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _ ↦ (by positivity)) lim]
    ring_nf
    rw [mul_two]
    gcongr
    field_simp
    exact hN
  · unfold AntitoneOn
    intro a ha b hb h
    beta_reduce
    simp at ha hb
    gcongr
  · convert! integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1) (by linarith : -N < 0) using 2
    simp
  · exact fun _ _ ↦ (by positivity)

lemma sum_M_eq_summand_le {N : ℕ} (hN : 0 < N) :
    |∑ n ∈ range N, M_eq_summand n - (M - γ)| ≤ 4 / N := by
  rw [← tsum_M_eq_summand_eq, ← M_eq_summable.sum_add_tsum_nat_add N]
  simp only [sub_add_cancel_left, abs_neg]
  rw [← norm_eq_abs]
  have summable := summable_nat_add_iff N|>.mpr M_eq_summable.norm
  apply norm_tsum_le_tsum_norm summable|>.trans
  apply Summable.tsum_le_tsum (fun _ ↦ M_eq_summand_bound _) summable _|>.trans
  · conv => lhs; arg 1; ext; rw [← mul_one_div]
    rw [tsum_mul_left]
    push_cast
    grw [sum_one_div_sq_le (mod_cast hN)]
    ring_nf
    rfl
  · exact (summable_nat_add_iff N|>.mpr (summable_one_div_nat_pow.mpr one_lt_two))|>.const_div _

lemma sum_M_eq_summand_le' {x : ℝ} (hx : 2 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_summand n - (M - γ)| ≤ 4 / x := by
  have := sum_M_eq_summand_le (by grind : 0 < ⌊x⌋₊ + 1)
  rw [Nat.range_eq_Icc_zero_sub_one _ (by grind), ← add_sum_Ioc_eq_sum_Icc (by grind),
    (by simp : M_eq_summand 0 = 0), zero_add] at this
  simp only [add_tsub_cancel_right, Nat.cast_add, Nat.cast_one] at this
  grw [this]
  gcongr
  exact Nat.lt_floor_add_one _|>.le

theorem E₃.abs_le : ∃ C, ∀ x, 2 ≤ x → |E₃ x| ≤ C / log x := by
  unfold E₃
  refine ⟨4 + (log 4 + 6 + E₁), fun x hx ↦ ?_⟩
  calc
  _ = |(∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_summand n - (M - γ)) - E₂p x| := by
    unfold E₂p
    have (n : ℕ) : M_eq_summand n = (if n.Prime then log (1 - 1 / n) else 0) + (if n.Prime then (1 : ℝ) / n else 0) := by
      unfold M_eq_summand
      split_ifs
      · rfl
      · ring
    simp_rw [this]
    rw [sum_filter, sum_filter, sum_add_distrib, γ.eq_eulerMascheroni]
    ring_nf
  _ ≤ _ := by
    grw [abs_sub, E₂p.abs_le hx, sum_M_eq_summand_le' hx]
    have : 4 / x ≤ 4 / log x := by
      gcongr
      · exact log_pos (by linarith)
      · exact log_le_self (by linarith)
    grw [this]
    rw [← add_div]

theorem E₃.bound : E₃ =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [isBigO_iff, norm_eq_abs, eventually_atTop]
    obtain ⟨ C, hC ⟩ := E₃.abs_le
    use C, 2
    convert hC using 3 with x hx
    have : 0 < log x := by apply log_pos; linarith
    have : 0 < 1 / log x := by positivity
    grind [abs_of_pos this]

theorem E₃.bound' : E₃ =o[atTop] (fun _ ↦ (1:ℝ)) := E₃.bound.trans_isLittleO inv_log_eq_o_one

theorem E₃.bound'' : (fun x ↦ ∏ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1 - (1:ℝ) / p)) ~[atTop] (fun x ↦ exp (-eulerMascheroniConstant) / log x) := by
   rw [isEquivalent_iff_tendsto_one]
   · convert Tendsto.congr' ?_ (Tendsto.rexp ((isLittleO_one_iff ℝ).mp E₃.bound')) using 2 with x
     · simp
     simp only [EventuallyEq.iff_eventually, Pi.div_apply, eventually_atTop]; use 2; intro x hx
     rw [prod_one_minus_div_prime_eq (by linarith)]
     have : 0 < log x := by apply log_pos; linarith
     field_simp
   simp only [ne_eq, div_eq_zero_iff, exp_ne_zero, log_eq_zero, eventually_atTop]; use 2
   grind

end Mertens
end

/- Analytic prerequisites from the merged proof `Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R3.H3.R1.H2.R1.H1.R1.H1`. -/

section kitPNT
/-
# Prime number theorem

Route: Newman's analytic theorem (Zagier's version) in Mellin form, with the contour replaced by
rectangles, so only Mathlib's Cauchy-Goursat for rectangles is needed.

* `RI_pole`: rectangle Cauchy formula `∮ H(z)/z dz = 2πi H(0)` for `[-a,c]×[-b,b]`, `0<a≤c`.
* `newman` / `newman_real`: if `a` is bounded measurable on `[1,∞)` and `∫_1^∞ a(x)x^{-z-1}dx`
  extends holomorphically to an open set containing `Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges.
* `taub`: monotone `S` with convergent `∫_1^X (S(x)/x - c)/x dx` has `S(x)/x → c`.
* `tendsto_psiAP`: PNT in arithmetic progressions, `ψ(x;q,b)/x → 1/φ(q)` for `b` a unit
  (input: Mathlib's `LFunctionResidueClassAux` and non-vanishing of Dirichlet L-functions).
* `tendsto_psi_div`, `tendsto_theta_div`, `tendsto_primeCounting_div`,
  `primeCounting_isEquivalent`, `tendsto_primeCounting_nat`: the PNT.
-/

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval

namespace OMAPNT

/- ## Rectangle integrals -/

/-- Boundary integral of `f` over the rectangle `[x0,x1] × [y0,y1]` (counterclockwise). -/
noncomputable def RI (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))

theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this

theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity

theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring

theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring

theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)

theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)

theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ii_inv_horiz (by linarith) _ _)
      (ii_inv_horiz hb.ne' _ _)]
    simp_rw [inv_sub_inv_horiz _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_inv_vert ha.ne' _ _).const_mul _)
        ((ii_inv_vert (by linarith) _ _).const_mul _)]
    simp_rw [inv_sub_inv_vert _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring

/-- Integrability of `f` on the four sides of a rectangle. -/
def RIable (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 ∧
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1

theorem RIable_of_contOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : RIable f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_ <;> intro t ht <;>
    simp only [Set.mem_sdiff, mem_reProdIm, mem_singleton_iff] <;>
    refine ⟨⟨by simp [ht], by simp [ht]⟩, fun h => ?_⟩ <;>
    first
    | (have := congrArg Complex.im h; simp at this; tauto)
    | (have := congrArg Complex.re h; simp at this; tauto)

theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem RI_congr {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 → f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∀ c : ℝ, c ≠ 0 → ∀ x : ℝ, f (x + c * I) = g (x + c * I) := fun c hc x =>
    h _ (fun h' => by have := congrArg Complex.im h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 → ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg Complex.re h'; simp at this; exact hc this)
  simp only [e1 _ hy0, e1 _ hy1, e2 _ hx0, e2 _ hx1]

theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

theorem RI_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I := by
  rw [RI_split (m := a) (ii_inv_horiz (by simp; linarith) _ _) (ii_inv_horiz (by simp; linarith) _ _)
    (ii_inv_horiz hb.ne' _ _) (ii_inv_horiz hb.ne' _ _), RI_inv_sym ha hb, RI_eq_zero, add_zero]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_inv
  intro h
  rw [mem_reProdIm, h] at hz
  simp [uIcc_of_le hac] at hz
  linarith [hz.1]

theorem RI_pole {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0 := by
  have h0 : (0 : ℂ) ∈ V := hR (by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
      mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H 0) V :=
    (differentiableOn_dslope (hV.mem_nhds h0)).mpr hH
  have hx0 : (-a) ≠ 0 := by linarith
  have hx1 : c ≠ 0 := by linarith
  have hy0 : (-b) ≠ 0 := by linarith
  have hy1 : b ≠ 0 := by linarith
  have hcongr : RI (fun z => H z / z) (-a) c (-b) b =
      RI (fun z => dslope H 0 z + H 0 * z⁻¹) (-a) c (-b) b := by
    apply RI_congr _ hx0 hx1 hy0 hy1
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hgc : ContinuousOn (dslope H 0) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) :=
    hg.continuousOn.mono (sdiff_subset.trans hR)
  have hic : ContinuousOn (fun z : ℂ => H 0 * z⁻¹) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hz.2)
  rw [hcongr, RI_add (RIable_of_contOn hgc hx0 hx1 hy0 hy1) (RIable_of_contOn hic hx0 hx1 hy0 hy1),
    RI_const_mul, RI_inv ha hb hac, RI_eq_zero (hg.mono hR)]
  ring

/- ## Newman's analytic theorem, Mellin form -/

/-- Truncated Mellin transform `∫_1^X a(x) x^{-z-1} dx`. -/
noncomputable def GX (a : ℝ → ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)

/-- Mellin transform `∫_1^∞ a(x) x^{-z-1} dx`. -/
noncomputable def Gint (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (a x : ℂ) * (x : ℂ) ^ (-z - 1)

section analytic

variable {a : ℝ → ℝ} {B : ℝ}

theorem norm_integrand_le (hbd : ∀ x, 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (Real.rpow_nonneg (by linarith) _)

theorem aesm_integrand (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (Complex.measurable_ofReal.comp hmeas).mul (Complex.measurable_ofReal.pow_const _)

theorem integrableOn_integrand (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1) (by linarith)).const_mul B)
    (aesm_integrand hmeas z _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact norm_integrand_le hbd z (le_trans hc (le_of_lt hx))

theorem tail_eq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1) := by
  unfold Gint GX
  rw [intervalIntegral.integral_of_le hX, ← Ioc_union_Ioi_eq_Ioi hX,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_integrand hmeas hbd hz le_rfl).mono_set Ioc_subset_Ioi_self)
      (integrableOn_integrand hmeas hbd hz hX)]
  ring

theorem tail_bound (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re) := by
  rw [tail_eq hmeas hbd hz hX]
  have hint := (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1)
    (by linarith : (0 : ℝ) < X)).const_mul B
  calc _ ≤ ∫ x in Ioi X, B * x ^ (-z.re - 1) := by
        refine norm_integral_le_of_norm_le hint ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        exact norm_integrand_le hbd z (le_trans hX (le_of_lt hx))
    _ = B * (X ^ (-z.re) / z.re) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, neg_div, div_neg, neg_neg]

theorem head_bound (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have h0 : (0 : ℝ) ∉ [[1, X]] := by
    rw [uIcc_of_le hX]; intro h; linarith [h.1]
  unfold GX
  calc _ ≤ ∫ x in (1 : ℝ)..X, B * x ^ (-z.re - 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hX
          (Eventually.of_forall fun x hx => norm_integrand_le hbd z (le_of_lt hx.1)) ?_
        exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul B
    _ = B * ((X ^ (-z.re) - 1) / (-z.re)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, Real.one_rpow]
    _ ≤ B * (X ^ (-z.re) / (-z.re)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith

theorem rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1 := by
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  simp only [mul_neg, Real.exp_eq_one_iff]
  ring

theorem tail_bound_exp (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (tail_bound hmeas hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / z.re := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem head_bound_exp (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (head_bound hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / (-z.re) := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem GX_differentiable (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X) := by
  set f : ℝ → ℂ := (Ioc 1 X).indicator (fun t => (a t : ℂ)) with hf
  have hfe : ∀ z, GX a X z = mellin f (-z) := by
    intro z
    unfold GX mellin
    rw [intervalIntegral.integral_of_le hX]
    have : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • f t =
        (Ioc 1 X).indicator (fun t => (a t : ℂ) * (t : ℂ) ^ (-z - 1)) t := by
      intro t; by_cases ht : t ∈ Ioc 1 X <;> simp [f, ht, mul_comm]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Ioi (0 : ℝ) ∩ Ioc 1 X = Ioc 1 X := inter_eq_right.mpr
      (fun t (ht : t ∈ Ioc 1 X) => show t ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith [ht.1])
    rw [hsub]
  have hfeq : GX a X = fun z => mellin f (-z) := funext hfe
  rw [hfeq]
  intro z
  have hm : DifferentiableAt ℂ (mellin f) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -z.re + 1) (b := -z.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine LocallyIntegrable.locallyIntegrableOn (Integrable.locallyIntegrable ?_) _
      rw [hf, integrable_indicator_iff measurableSet_Ioc]
      refine Measure.integrableOn_of_bounded (M := B) (by simp [Real.volume_Ioc])
        (Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
      simpa using hbd x (le_of_lt hx.1)
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop X] with t ht
      simp [f, ht.not_ge]
    · simp
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : t ∉ Ioc 1 X := fun h => by linarith [h.1, ht.2]
      simp [f, this]
    · simp

  exact hm.comp z differentiableAt_id.neg

end analytic

/- ## Kernel estimates -/

/-- Newman's kernel numerator `X^z (1 + z^2/R^2)` with `L = log X`. -/
noncomputable def KN (L R : ℝ) (z : ℂ) : ℂ := Complex.exp (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)

theorem KN_zero (L R : ℝ) : KN L R 0 = 1 := by simp [KN]

theorem KN_differentiable (L R : ℝ) : Differentiable ℂ (KN L R) := by
  unfold KN; fun_prop

theorem norm_PK (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold KN
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring

theorem pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e := by
  rw [norm_PK]
  have h1 : 0 ≤ ‖P‖ * Real.exp (z.re * L) := by positivity
  have hc : 0 ≤ c := le_trans h1 hP
  apply div_le_div₀ (mul_nonneg hc hd) (mul_le_mul hP hq (norm_nonneg _) hc) he hz

theorem q_top {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R := by
  set x := z.re
  set y := z.im
  have hz : z = x + y * I := (re_add_im z).symm
  have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    have : y ^ 2 = R ^ 2 := by rw [← sq_abs y, hy]
    exact_mod_cast this
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  have e : 1 + z ^ 2 / (R : ℂ) ^ 2 = ((x : ℂ) ^ 2 + 2 * x * y * I) / (R : ℂ) ^ 2 := by
    rw [eq_div_iff hR2, add_mul, div_mul_cancel₀ _ hR2, hz]
    linear_combination (-1 : ℂ) * hy2 + (y : ℂ) ^ 2 * I_sq
  rw [e, norm_div]
  have hn : ‖(x : ℂ) ^ 2 + 2 * x * y * I‖ ≤ |x| ^ 2 + 2 * |x| * |y| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [Complex.norm_real]
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_div_iff₀ (by positivity) hR]
  have hx0 := abs_nonneg x
  rw [hy] at hn
  nlinarith [mul_le_mul_of_nonneg_left hx hx0]

theorem q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
  have hzn : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
      _ ≤ 2 * R := by linarith
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          norm_one]
    _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
        gcongr
    _ = 5 := by field_simp; ring

theorem abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := Real.add_one_le_exp (-(x * L))
  have h2 : Real.exp (-(x * L)) * Real.exp (x * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (x * L)
  nlinarith

/- ## Newman's contour estimate -/

theorem ii_h {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem ii_v {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem memh {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hx, hc], fun h => ?_⟩
  have := congrArg Complex.im (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg Complex.re (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem uIcc_sub {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]] := by
  rw [uIcc_of_le hab] at hx; rw [uIcc_of_le hcd]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem nb {F : ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := C)
    (fun x hx => h x (by rwa [uIoc_of_le hab] at hx))
  rwa [abs_of_nonneg (by linarith)] at this

theorem norm9 (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖ := by
  have hI : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, Complex.norm_I, one_mul]
  have e1 := norm_sub_le ((a1 - a2 + I * a3) + (f1 - f2 - I * f3)) (h1 - h2 - I * h3)
  have e2 := norm_add_le (a1 - a2 + I * a3) (f1 - f2 - I * f3)
  have e3 := norm_add_le (a1 - a2) (I * a3)
  have e4 := norm_sub_le a1 a2
  have e5 := norm_sub_le (f1 - f2) (I * f3)
  have e6 := norm_sub_le f1 f2
  have e7 := norm_sub_le (h1 - h2) (I * h3)
  have e8 := norm_sub_le h1 h2
  rw [hI] at e3 e5 e7
  linarith

section core

variable {a : ℝ → ℝ} {B : ℝ}

theorem newman_core (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ℝ, 1 < X →
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hK0 : IsCompact ([[0, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hK0U : [[0, R]] ×ℂ [[-R, R]] ⊆ U := fun z hz => hHP z (by
    rw [mem_reProdIm, uIcc_of_le hR.le] at hz; exact hz.1.1)
  obtain ⟨δ0, hδ0, hthick⟩ := hK0.exists_cthickening_subset_open hU hK0U
  set δ := min δ0 R with hδdef
  have hδ : 0 < δ := lt_min hδ0 hR
  have hδR : δ ≤ R := min_le_right _ _
  have hδδ0 : δ ≤ δ0 := min_le_left _ _
  have hDU : [[-δ, R]] ×ℂ [[-R, R]] ⊆ U := by
    intro z hz
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hz
    by_cases h0 : 0 ≤ z.re
    · exact hK0U (by
        rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        exact ⟨⟨h0, hz.1.2⟩, hz.2⟩)
    · apply hthick
      refine Metric.mem_cthickening_of_dist_le z ((z.im : ℂ) * I) δ0 _ ?_ ?_
      · rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          mul_im, add_zero]
        exact ⟨⟨le_rfl, hR.le⟩, hz.2⟩
      · rw [Complex.dist_eq]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith [hz.1.1]
  have hDc : IsCompact ([[-δ, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hDc.exists_bound_of_continuousOn (hG.continuousOn.mono hDU)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGM : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]], ‖G z‖ ≤ M :=
    fun z hz => (hM0 z hz).trans (le_max_left _ _)
  refine ⟨6 * M * δ / R ^ 2 + 10 * M * R / δ, δ, hδ, fun X hX => ?_⟩
  set L := Real.log X with hLdef
  have hL : 0 < L := Real.log_pos hX
  have hX1 : 1 ≤ X := hX.le
  set f : ℂ → ℂ := fun z => G z * KN L R z / z with hfdef
  set g : ℂ → ℂ := fun z => GX a X z * KN L R z / z with hgdef
  have hP1 : RI f (-δ) R (-R) R = 2 * Real.pi * I * G 0 := by
    have := RI_pole (H := fun z => G z * KN L R z) hδ hR hδR hU hDU
      (hG.mul (KN_differentiable L R).differentiableOn)
    rw [KN_zero, mul_one] at this
    exact this
  have hP2 : RI g (-R) R (-R) R = 2 * Real.pi * I * GX a X 0 := by
    have := RI_pole (H := fun z => GX a X z * KN L R z) hR hR le_rfl isOpen_univ (subset_univ _)
      ((GX_differentiable hmeas hbd hX1).mul (KN_differentiable L R)).differentiableOn
    rw [KN_zero, mul_one] at this
    exact this
  have hfc : ContinuousOn f ([[-δ, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((hG.continuousOn.mono (sdiff_subset.trans hDU)).mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hgc : ContinuousOn g ([[-R, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((GX_differentiable hmeas hbd hX1).continuous.continuousOn.mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hR0 : R ≠ 0 := hR.ne'
  have hmR0 : (-R) ≠ 0 := by linarith
  have hmRm : (-R) ∈ [[-R, R]] := left_mem_uIcc
  have hRm : R ∈ [[-R, R]] := right_mem_uIcc
  have hRmD : R ∈ [[-δ, R]] := right_mem_uIcc
  have hRδ : -R ≤ -δ := by linarith
  -- integrability
  have fb1 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have fb2 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have ft1 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have ft2 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have gb1 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have gb2 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have gt1 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have gt2 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have fr : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hfc (fun y hy => memv hRmD hy hR0)
  have gr : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hgc (fun y hy => memv hRm hy hR0)
  -- decomposition
  unfold RI at hP1 hP2
  rw [← intervalIntegral.integral_add_adjacent_intervals fb1 fb2,
    ← intervalIntegral.integral_add_adjacent_intervals ft1 ft2] at hP1
  rw [← intervalIntegral.integral_add_adjacent_intervals gb1 gb2,
    ← intervalIntegral.integral_add_adjacent_intervals gt1 gt2] at hP2
  have hA1 := intervalIntegral.integral_sub fb2 gb2
  have hA2 := intervalIntegral.integral_sub ft2 gt2
  have hA3 := intervalIntegral.integral_sub fr gr
  have key : 2 * Real.pi * I * (G 0 - GX a X 0) =
      ((∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))) -
        (∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))) +
        I * (∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I)))) +
      ((∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-δ)..0, f (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I))) -
      ((∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-R)..0, g (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I))) := by
    rw [mul_sub, ← hP1, ← hP2, hA1, hA2, hA3]
    ring
  -- pointwise bounds
  have hRpos2 : 0 < R ^ 2 := by positivity
  have pA : ∀ z : ℂ, 0 < z.re → z.re ≤ R → |z.im| = R → ‖f z - g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1]; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1 hX1) (q_top hR h3 (by rw [abs_of_pos h1]; exact h2))
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    calc _ ≤ _ := this
      _ = 3 * B / R ^ 2 := by rw [abs_of_pos h1]; have := h1.ne'; field_simp
  have pAv : ∀ z : ℂ, z.re = R → |z.im| ≤ R → ‖f z - g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : 0 < z.re := h1 ▸ hR
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1']; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1' hX1) (q_box hR (by rw [h1, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_of_pos hR] at this; exact this) hR (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1]; field_simp
  have pH : ∀ z : ℂ, -R ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨h1, by linarith⟩
    have hzn : R ≤ ‖z‖ := by rw [← h3]; exact abs_im_le_norm z
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
        (head_bound_exp hbd h2 hX1) (q_top hR h3 hzR) hzn hR (by positivity)
      calc _ ≤ _ := this
        _ = 3 * B / R ^ 2 := by
          rw [abs_of_neg h2]; have : z.re ≠ 0 := by linarith
          field_simp
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z) le_rfl (q_top hR h3 hzR) hzn hR
        (by positivity)
      rw [h2] at this
      simp only [abs_zero, mul_zero, zero_div] at this
      exact this.trans (by positivity)
  have pHv : ∀ z : ℂ, z.re = -R → |z.im| ≤ R → ‖g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : z.re < 0 := by linarith
    have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
      (head_bound_exp hbd h1' hX1) (q_box hR (by rw [h1, abs_neg, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hR] at this; exact this) hR
      (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1, neg_neg]; field_simp
  have pF : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖f z‖ ≤ 3 * M / (R ^ 2 * L) := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨h1, by linarith⟩, abs_le.mp h3.le⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (z.re * L) :=
      mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP (q_top hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := abs_mul_exp_le h2 hL
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 3 * M / R ^ 2 * (|z.re| * Real.exp (z.re * L)) := by field_simp
      _ ≤ 3 * M / R ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * M / (R ^ 2 * L) := by field_simp
  have pFv : ∀ z : ℂ, z.re = -δ → |z.im| ≤ R → ‖f z‖ ≤ 5 * M * Real.exp (-(δ * L)) / δ := by
    intro z h1 h3
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h3⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (-(δ * L)) := by
      rw [h1, neg_mul]
      exact mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP
      (q_box hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * Real.exp (-(δ * L)) / δ := by ring
  -- integral bounds
  have habsR : |(-R)| = R := by rw [abs_neg, abs_of_pos hR]
  have n1 : ‖∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2) (by simpa using habsR))
  have n2 : ‖∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n3 : ‖∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I))‖ ≤
      5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pAv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n4 : ‖∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n5 : ‖∫ x in (-δ)..0, f (x + (R : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n6 : ‖∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I)‖ ≤
      5 * M * Real.exp (-(δ * L)) / δ * (R - -R) :=
    nb (by linarith) (fun y hy => pFv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n7 : ‖∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n8 : ‖∫ x in (-R)..0, g (x + (R : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n9 : ‖∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I)‖ ≤ 5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pHv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have hnorm : ‖2 * Real.pi * I * (G 0 - GX a X 0)‖ = 2 * Real.pi * ‖G 0 - GX a X 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [← hnorm, key]
  refine (norm9 _ _ _ _ _ _ _ _ _).trans ?_
  set e := Real.exp (-(δ * L)) with hedef
  have he : 0 ≤ e := (Real.exp_pos _).le
  have c1 : 3 * B / R ^ 2 * (R - 0) = 3 * B / R := by field_simp; ring
  have c3 : 5 * B / R ^ 2 * (R - -R) = 10 * B / R := by field_simp; ring
  have c7 : 3 * B / R ^ 2 * (0 - -R) = 3 * B / R := by field_simp; ring
  have c4 : 3 * M / (R ^ 2 * L) * (0 - -δ) = 3 * M * δ / R ^ 2 / L := by field_simp; ring
  have c6 : 5 * M * e / δ * (R - -R) = 10 * M * R / δ * e := by field_simp; ring
  have hCL : (6 * M * δ / R ^ 2 + 10 * M * R / δ) / L =
      6 * M * δ / R ^ 2 / L + 10 * M * R / δ / L := add_div _ _ _
  have hCe : (6 * M * δ / R ^ 2 + 10 * M * R / δ) * e =
      6 * M * δ / R ^ 2 * e + 10 * M * R / δ * e := add_mul _ _ _
  have p1 : 0 ≤ 10 * M * R / δ / L := by positivity
  have p2 : 0 ≤ 6 * M * δ / R ^ 2 * e := by positivity
  have c32 : 32 * B / R = 3 * B / R + 3 * B / R + 10 * B / R + 3 * B / R + 3 * B / R +
      10 * B / R := by ring
  have c44 : 6 * M * δ / R ^ 2 / L = 3 * M * δ / R ^ 2 / L + 3 * M * δ / R ^ 2 / L := by ring
  linarith

end core

section newmanthm

variable {a : ℝ → ℝ} {B : ℝ}

/-- **Newman's analytic theorem** (Mellin form): if `a` is bounded and measurable on `[1,∞)` and
its Mellin transform `∫_1^∞ a(x) x^{-z-1} dx` extends holomorphically to an open set containing
`Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges to the value at `0`. -/
theorem newman (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := newman_core hmeas hbd hU hHP hG hGeq hR
  have hT : Tendsto (fun X => C / Real.log X + C * Real.exp (-(δ * Real.log X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => C / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun X => Real.exp (-(δ * Real.log X))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_log_atTop.const_mul_atTop hδ)
    simpa using h1.add (h2.const_mul C)
  have hev := (hT.eventually (gt_mem_nhds hpe)).and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨hE, hX1⟩ := hN X hX
  have h32 : 32 * B / R < Real.pi * ε := by
    rw [hRdef, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := hb X hX1
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [Real.pi_pos]

/-- Real form of Newman's theorem. -/
theorem newman_real (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (newman hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [Function.comp, GX]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]

end newmanthm

/- ## Tauberian step: convergence of `∫ (S(x)/x - c)/x` forces `S(x)/x → c` -/

section tauberian

theorem taub {S : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hmono : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c) := by
  set F : ℝ → ℝ := fun x => (S x / x - c) / x with hF
  set I : ℝ → ℝ := fun X => ∫ x in (1 : ℝ)..X, F x with hIdef
  have hii : ∀ p q : ℝ, 0 < p → 0 < q → IntervalIntegrable F volume p q := by
    intro p q hp hq
    have h0 : ∀ x ∈ [[p, q]], x ≠ 0 := by
      intro x hx
      rcases le_total p q with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    have h1 : IntervalIntegrable (fun x => S x * (x⁻¹ * x⁻¹)) volume p q :=
      (hmono.intervalIntegrable).mul_continuousOn
        ((continuousOn_inv₀.mono (fun x hx => h0 x hx)).mul
          (continuousOn_inv₀.mono (fun x hx => h0 x hx)))
    have h2 : IntervalIntegrable (fun x : ℝ => c * x⁻¹) volume p q :=
      (ContinuousOn.intervalIntegrable
        (continuousOn_const.mul (continuousOn_inv₀.mono (fun x hx => h0 x hx))))
    refine (h1.sub h2).congr ?_
    intro x _
    simp only [hF]
    ring
  have hdiff : ∀ p q : ℝ, 1 ≤ p → 1 ≤ q → I q - I p = ∫ x in p..q, F x := by
    intro p q hp hq
    exact intervalIntegral.integral_interval_sub_left (hii 1 q one_pos (by linarith))
      (hii 1 p one_pos (by linarith))
  have hC : ∀ μ : ℝ, 0 < μ → Tendsto (fun x => I (μ * x) - I x) atTop (𝓝 0) := by
    intro μ hμ
    have := (hI.comp (tendsto_id.const_mul_atTop hμ)).sub hI
    simpa using this
  -- upper bound
  have up : ∀ ε > 0, ∀ᶠ x in atTop, S x / x ≤ c + ε := by
    intro ε hε
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := (c + ε) / μ - c with hd
    have hdpos : 0 < d := by
      rw [hd, sub_pos, lt_div_iff₀ hμ0, hμ]
      field_simp
      nlinarith
    set κ := d * (μ - 1) / μ with hκ
    have hκpos : 0 < κ := by positivity
    obtain ⟨x, hxS, hxC, hx1⟩ :=
      (h.and_eventually (((hC μ hμ0).eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop 1))).exists
    have hx0 : 0 < x := by linarith
    have hxS' : (c + ε) * x < S x := by
      rw [not_le, lt_div_iff₀ hx0] at hxS; exact hxS
    have hxle : x ≤ μ * x := by nlinarith
    have hge : κ ≤ ∫ t in x..μ * x, F t := by
      have hm := intervalIntegral.integral_mono_on hxle
        (intervalIntegrable_const (c := d / (μ * x))) (hii x (μ * x) hx0 (by positivity)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans (le_of_eq ?_) hm
        rw [hκ]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : (c + ε) * x < S t := lt_of_lt_of_le hxS' (hmono ht.1)
        have h2 : d ≤ S t / t - c := by
          rw [hd, sub_le_sub_iff_right, div_le_div_iff₀ hμ0 ht0]
          have : (c + ε) * t ≤ (c + ε) * (μ * x) := by
            apply mul_le_mul_of_nonneg_left ht.2; linarith
          nlinarith
        have h3 : d / (μ * x) ≤ d / t := div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        have h4 : d / t ≤ (S t / t - c) / t := div_le_div_of_nonneg_right h2 ht0.le
        simp only [hF]
        linarith
    have := hdiff x (μ * x) hx1 (by nlinarith)
    simp only [hIdef] at hxC this
    linarith
  -- lower bound
  have lo : ∀ ε > 0, ε < c → ∀ᶠ x in atTop, c - ε ≤ S x / x := by
    intro ε hε hεc
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := c - (c - ε) * μ with hd
    have hdpos : 0 < d := by
      rw [hd, hμ]
      have : (c - ε) * (1 + ε / (2 * c)) = c - ε / 2 - ε ^ 2 / (2 * c) := by field_simp; ring
      rw [this]
      have : 0 < ε ^ 2 / (2 * c) := by positivity
      linarith
    set κ := d * (1 - μ⁻¹) with hκ
    have hκpos : 0 < κ := by
      have : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
      have : 0 < 1 - μ⁻¹ := by linarith
      positivity
    have hC' : Tendsto (fun y => I (μ⁻¹ * y) - I y) atTop (𝓝 0) := hC μ⁻¹ (inv_pos.mpr hμ0)
    obtain ⟨y, hyS, hyC, hy1⟩ :=
      (h.and_eventually ((hC'.eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop μ))).exists
    have hy0 : 0 < y := by linarith
    set x := μ⁻¹ * y with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : 1 ≤ x := by
      rw [hxdef, ← div_eq_inv_mul, le_div_iff₀ hμ0]; linarith
    have hyx : y = μ * x := by rw [hxdef]; field_simp
    have hyS' : S y < (c - ε) * y := by
      rw [not_le, div_lt_iff₀ hy0] at hyS; exact hyS
    have hxle : x ≤ y := by rw [hyx]; nlinarith
    have hle : ∫ t in x..y, F t ≤ -κ := by
      have hm := intervalIntegral.integral_mono_on hxle (hii x y hx0 hy0)
        (intervalIntegrable_const (c := -d / y)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans hm (le_of_eq ?_)
        rw [hκ, hyx]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : S t < (c - ε) * y := lt_of_le_of_lt (hmono ht.2) hyS'
        have hyt : y ≤ μ * t := by rw [hyx]; nlinarith [ht.1]
        have h2 : S t / t - c ≤ -d := by
          rw [hd, div_sub' ht0.ne', div_le_iff₀ ht0]
          have : (c - ε) * y ≤ (c - ε) * (μ * t) :=
            mul_le_mul_of_nonneg_left hyt (by linarith)
          nlinarith
        have h3 : (S t / t - c) / t ≤ -d / t := div_le_div_of_nonneg_right h2 ht0.le
        have h4 : -d / t ≤ -d / y := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        simp only [hF]
        linarith
    have := hdiff x y hx1 (by linarith)
    simp only [hIdef] at hyC this
    linarith
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := min ((c - a') / 2) (c / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hεc : ε < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hεa : ε < c - a' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [lo ε hε0 hεc] with x hx
    linarith
  · intro a' ha'
    filter_upwards [up ((a' - c) / 2) (by linarith)] with x hx
    linarith

end tauberian

/- ## Primes in arithmetic progressions and the Prime Number Theorem -/

section application

open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter

variable {q : ℕ}

/-- Chebyshev's `ψ` restricted to the residue class `b` mod `q`. -/
noncomputable def psiAP (b : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass b k

theorem psiAP_nonneg (b : ZMod q) (x : ℝ) : 0 ≤ psiAP b x :=
  Finset.sum_nonneg fun k _ => residueClass_nonneg b k

theorem psiAP_mono (b : ZMod q) : Monotone (psiAP b) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k

theorem Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem psiAP_le (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, psiAP, Icc_one_eq_Ioc_zero]
  exact Finset.sum_le_sum fun k _ => residueClass_le b k

theorem psiAP_measurable (b : ZMod q) : Measurable (psiAP b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, residueClass b k)).comp
    Nat.measurable_floor

theorem psiAP_div_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (psiAP_nonneg b x) hx0.le), div_le_iff₀ hx0]
  exact psiAP_le b hx0.le

theorem A_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h1 := psiAP_div_bound b hx
  have h2 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc _ ≤ |psiAP b x / x| + |(q.totient : ℝ)⁻¹| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h2]; linarith

theorem A_measurable (b : ZMod q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) :=
  ((psiAP_measurable b).div measurable_id).sub measurable_const

variable [NeZero q]

/-- The open set on which the auxiliary function is holomorphic (shifted by one). -/
def Uq (q : ℕ) [NeZero q] : Set ℂ :=
  {z | z + 1 ≠ 0} ∩ {z | LFunctionTrivChar₁ q (z + 1) ≠ 0} ∩
    ⋂ χ ∈ {χ : DirichletCharacter ℂ q | χ ≠ 1}, {z | LFunction χ (z + 1) ≠ 0}

theorem Uq_open : IsOpen (Uq q) := by
  refine ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun ((differentiable_LFunctionTrivChar₁ q).continuous.comp (by fun_prop))
      continuous_const)).inter ?_
  refine Set.Finite.isOpen_biInter (Set.toFinite _) fun χ hχ => ?_
  exact isOpen_ne_fun ((differentiable_LFunction hχ).continuous.comp (by fun_prop))
    continuous_const

theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · exact LFunctionTrivChar₁_apply_one_ne_zero q
  · simp only [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)

theorem mem_Uq {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, LFunctionTrivChar₁_ne_zero hs⟩, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simp only [mem_iInter₂, mem_ofPred_eq]
    intro χ hχ
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

/-- The shifted auxiliary function `(Aux(z+1) - 1/φ(q)) / (z+1)`. -/
noncomputable def Gq (b : ZMod q) (z : ℂ) : ℂ :=
  (LFunctionResidueClassAux b (z + 1) - (q.totient : ℂ)⁻¹) / (z + 1)

theorem aux_differentiableAt (b : ZMod q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s := by
  unfold LFunctionResidueClassAux
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div _ (differentiable_LFunctionTrivChar₁ q s) h1
    exact (((differentiable_LFunctionTrivChar₁ q).analyticAt s).deriv.differentiableAt).neg
  · apply DifferentiableAt.fun_sum
    intro χ hχ
    have hχ1 : χ ≠ 1 := by simpa using hχ
    apply DifferentiableAt.div _ (differentiable_LFunction hχ1 s) (h2 χ hχ1)
    exact (((differentiable_LFunction hχ1).analyticAt s).deriv.differentiableAt).const_mul _

theorem Gq_differentiableOn (b : ZMod q) : DifferentiableOn ℂ (Gq b) (Uq q) := by
  intro z hz
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  simp only [mem_iInter₂, mem_ofPred_eq] at hz1 hz2 hz3
  apply DifferentiableAt.differentiableWithinAt
  unfold Gq
  have hD : DifferentiableAt ℂ
      (fun w => LFunctionResidueClassAux b (w + 1) - (q.totient : ℂ)⁻¹) z :=
    ((aux_differentiableAt b hz2 hz3).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)).sub_const _
  exact hD.div (by fun_prop) hz1

theorem Gq_eq (b : ZMod q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z := by
  set s := z + 1 with hsdef
  have hs : 1 < s.re := by simp [hsdef]; linarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hre : (-z - 1).re < -1 := by simp; linarith
  have I1 : IntegrableOn (fun t : ℝ => ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    integrableOn_integrand ((psiAP_measurable b).div measurable_id)
      (fun x hx => psiAP_div_bound b hx) hz le_rfl
  have I2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have h1 : Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z =
      (∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) -
        ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) := by
    unfold Gint
    rw [← integral_sub I1 I2]
    congr 1; ext t; push_cast; ring
  have h2 : ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) =
      ((q.totient : ℝ)⁻¹ : ℂ) / z := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
    simp only [ofReal_one, one_cpow, sub_add_cancel]
    field_simp
  have h3 : ∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
        (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by simp at ht; linarith)
    have e : -(s + 1) = (-z - 1) - 1 := by rw [hsdef]; ring
    simp only [e, cpow_sub _ _ ht0, cpow_one, psiAP]
    push_cast
    field_simp
  have hS : LSeriesSummable (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one b).trans_lt (by exact_mod_cast hs))
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((psiAP b n : ℝ) : ℂ) := by
      simp [psiAP, Nat.floor_natCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiAP_nonneg b _),
      Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact psiAP_le b (Nat.cast_nonneg _)
  have h4 := LSeries_eq_mul_integral (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) zero_le_one hs hS hO
  have h5 := eqOn_LFunctionResidueClassAux hb (show s ∈ {s : ℂ | 1 < s.re} from hs)
  simp only at h5
  have hsz : s - 1 = z := by rw [hsdef]; ring
  rw [hsz] at h5
  rw [h1, h2, h3]
  unfold Gq
  rw [← hsdef, h5, h4]
  push_cast
  field_simp
  ring

/-- **Prime number theorem in arithmetic progressions**: `ψ(x; q, b) / x → 1/φ(q)`. -/
theorem tendsto_psiAP (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  exact taub hc (psiAP_mono b)
    (newman_real (A_measurable b) (fun x hx => A_bound b hx) Uq_open (fun z hz => mem_Uq hz)
      (Gq_differentiableOn b) (fun z hz => Gq_eq b hb hz))

end application

/- ## The Prime Number Theorem -/

section pnt

theorem psiAP_one (x : ℝ) : psiAP (1 : ZMod 1) x = Chebyshev.psi x := by
  rw [psiAP, Chebyshev.psi, Icc_one_eq_Ioc_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 1) = 1}) (Subsingleton.elim _ _) _

/-- `ψ(x) / x → 1`. -/
theorem tendsto_psi_div : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have := tendsto_psiAP (q := 1) (1 : ZMod 1) isUnit_one
  simpa [psiAP_one] using this

/-- `θ(x) / x → 1`. -/
theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h0 : Tendsto (fun x => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => C / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      calc (Chebyshev.psi x - Chebyshev.theta x) / x ≤ C * Real.sqrt x / x :=
            div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / Real.sqrt x := by
            rw [div_eq_div_iff hx.ne' hs.ne', mul_assoc, hsq]
  have := tendsto_psi_div.sub h0
  simp only [sub_zero] at this
  refine this.congr fun x => ?_
  ring

/-- **Prime Number Theorem**: `π(x) / (x / log x) → 1`. -/
theorem tendsto_primeCounting_div : Tendsto
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.bound
  have hE : Tendsto (fun x => ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x) *
      (Real.log x / x)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => |C| / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hC, eventually_gt_atTop 1] with x hx hx1
    have hl : 0 < Real.log x := Real.log_pos hx1
    have hx0 : 0 < x := by linarith
    rw [norm_mul, Real.norm_eq_abs (Real.log x / x), abs_of_pos (by positivity)]
    rw [Real.norm_eq_abs (x / Real.log x ^ 2), abs_of_pos (by positivity)] at hx
    calc _ ≤ C * (x / Real.log x ^ 2) * (Real.log x / x) :=
          mul_le_mul_of_nonneg_right hx (by positivity)
      _ = C / Real.log x := by field_simp
      _ ≤ |C| / Real.log x := div_le_div_of_nonneg_right (le_abs_self C) hl.le
  have := tendsto_theta_div.add hE
  simp only [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  field_simp
  ring

/-- **Prime Number Theorem**, asymptotic-equivalence form: `π(x) ~ x / log x`. -/
theorem primeCounting_isEquivalent : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop]
    (fun x : ℝ => x / Real.log x) :=
  isEquivalent_of_tendsto_one tendsto_primeCounting_div

/-- **Prime Number Theorem** for natural numbers: `π(n) / (n / log n) → 1`. -/
theorem tendsto_primeCounting_nat : Tendsto
    (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log n)) atTop (𝓝 1) := by
  have := tendsto_primeCounting_div.comp tendsto_natCast_atTop_atTop
  refine this.congr fun n => ?_
  simp [Function.comp, Nat.floor_natCast]

end pnt

end OMAPNT

end kitPNT

/- Analytic prerequisites from the merged proof `Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H1.R1.H4.R1.H1`. -/

namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.PairedDeficitPositivity

open Filter Set
open scoped Topology

theorem mass_lower_bound {b : ℝ → ℝ} {l u m : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hc : ContinuousOn b (Icc l u)) (hbl : m ≤ b l)
    (hd : ∀ t ∈ Ioo l u, ∃ v, HasDerivAt (fun s => s * b s) v t ∧ m ≤ v) :
    m ≤ b u := by
  have hcM : ContinuousOn (fun s => s * b s) (Icc l u) := continuousOn_id.mul hc
  have hdM : DifferentiableOn ℝ (fun s => s * b s) (interior (Icc l u)) := by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨v, hv, _⟩ := hd t ht
    exact hv.differentiableAt.differentiableWithinAt
  have hder : ∀ t ∈ interior (Icc l u), m ≤ deriv (fun s => s * b s) t := by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨v, hv, hm⟩ := hd t ht
    simpa only [hv.deriv] using hm
  have h := (convex_Icc l u).mul_sub_le_image_sub_of_le_deriv hcM hdM hder
    l ⟨le_rfl, hlu⟩ u ⟨hlu, le_rfl⟩ hlu
  have hbase : l * m ≤ l * b l := mul_le_mul_of_nonneg_left hbl hl.le
  have hu : 0 < u := lt_of_lt_of_le hl hlu
  nlinarith

theorem feedback_lower_bound_upto {b : ℝ → ℝ} {r m : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r))
    (hi : ∀ s ∈ Icc r (r + 1), m ≤ b s)
    (hd : ∀ s, r + 1 < s →
      ∃ v, HasDerivAt (fun t => t * b t) v s ∧ b (s - 1) ≤ v)
    (n : ℕ) : ∀ s ∈ Icc r (r + 1 + n), m ≤ b s := by
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    intro s hs
    by_cases hsn : s ≤ r + 1 + n
    · exact ih s ⟨hs.1, hsn⟩
    · have hbase : r + 1 + n < s := lt_of_not_ge hsn
      apply mass_lower_bound (l := r + 1 + n) (by positivity) hbase.le
      · exact hc.mono (fun t ht => by change r ≤ t; linarith [ht.1])
      · exact ih _ ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], le_rfl⟩
      · intro t ht
        obtain ⟨v, hv, hvb⟩ := hd t (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n])
        refine ⟨v, hv, le_trans (ih (t - 1) ⟨?_, ?_⟩) hvb⟩
        · linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]
        · push_cast at hs
          linarith [ht.2, hs.2]

theorem feedback_lower_bound {b : ℝ → ℝ} {r m : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r))
    (hi : ∀ s ∈ Icc r (r + 1), m ≤ b s)
    (hd : ∀ s, r + 1 < s →
      ∃ v, HasDerivAt (fun t => t * b t) v s ∧ b (s - 1) ≤ v)
    {s : ℝ} (hs : r ≤ s) : m ≤ b s := by
  obtain ⟨n, hn⟩ := exists_nat_ge (s - r - 1)
  exact feedback_lower_bound_upto hr hc hi hd n s ⟨hs, by linarith⟩

theorem feedback_not_tendsto_zero {b d : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r)) (hz : b r = 0)
    (hi : ∀ s ∈ Ioc r (r + 1), 0 < b s)
    (hp : ∀ s, r < s → 0 < d s)
    (hd : ∀ s, r + 1 < s →
      HasDerivAt (fun t => t * b t) (b (s - 1) + d (s - 1)) s) :
    ¬ Tendsto b atTop (𝓝 0) := by
  have hder : ∀ s, r + 1 < s →
      ∃ v, HasDerivAt (fun t => t * b t) v s ∧ b (s - 1) ≤ v := by
    intro s hs
    exact ⟨_, hd s hs, by linarith [hp (s - 1) (by linarith)]⟩
  have hn : ∀ s, r ≤ s → 0 ≤ b s := by
    apply fun s hs => feedback_lower_bound hr hc ?_ hder hs
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · simp [← h, hz]
    · exact (hi s ⟨h, hs.2⟩).le
  have hpos : ∀ s ∈ Icc (r + 1) (r + 2), 0 < b s := by
    intro s hs
    have hmono : StrictMonoOn (fun t => t * b t) (Icc (r + 1) s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuousOn_id.mul (hc.mono (by intro t ht; change r ≤ t; linarith [ht.1])))
      intro t ht
      rw [interior_Icc] at ht
      change 0 < deriv (fun t => t * b t) t
      rw [(hd t ht.1).deriv]
      exact add_pos_of_nonneg_of_pos (hn _ (by linarith [ht.1])) (hp _ (by linarith [ht.1]))
    have hmass : (r + 1) * b (r + 1) ≤ s * b s :=
      hmono.monotoneOn ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    have hfirst : 0 < b (r + 1) := hi _ ⟨by linarith, le_rfl⟩
    have hstart : 0 < (r + 1) * b (r + 1) := mul_pos (by linarith) hfirst
    have hspos : 0 < s := by linarith [hs.1]
    nlinarith
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_forall_le'
    (hc.mono (by intro t ht; change r ≤ t; linarith [ht.1])) hpos
  have htail : ∀ s, r + 1 ≤ s → m ≤ b s := by
    intro s hs
    apply feedback_lower_bound (r := r + 1) (by linarith)
      (hc.mono (by intro t ht; change r ≤ t; exact le_trans (by linarith) ht)) ?_ ?_ hs
    · simpa only [add_assoc, one_add_one_eq_two] using hmin
    · intro t ht
      exact hder t (by linarith)
  intro hlim
  have hevent : ∀ᶠ s in atTop, b s < m := (tendsto_order.mp hlim).2 m hm
  obtain ⟨s, hs, hsm⟩ := (hevent.and (eventually_ge_atTop (r + 1))).exists
  exact (not_lt_of_ge (htail s hsm)) hs

theorem first_zero_of_nonpos {z : ℝ → ℝ} (hc : ContinuousOn z (Ici 1))
    (hi : ∀ s ∈ Icc 1 2, 0 < z s) {S : ℝ} (hS : 1 ≤ S) (hzS : z S ≤ 0) :
    ∃ r, 2 < r ∧ z r = 0 ∧ ∀ s ∈ Ico 1 r, 0 < z s := by
  have h2 : 0 < z 2 := hi _ ⟨by norm_num, le_rfl⟩
  have hS2 : 2 < S := by
    by_contra h
    exact (not_lt_of_ge hzS) (hi S ⟨hS, le_of_not_gt h⟩)
  let Z : Set ℝ := Icc 2 S ∩ z ⁻¹' {0}
  have hcont : ContinuousOn z (Icc 2 S) := hc.mono (by intro t ht; change 1 ≤ t; linarith [ht.1])
  have hcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc' hS2.le hcont ⟨hzS, h2.le⟩
  have hne : Z.Nonempty := ⟨t, ht, hzt⟩
  obtain ⟨r, hr⟩ := hcompact.exists_isLeast hne
  have hr2 : 2 ≤ r := hr.1.1.1
  have hrS : r ≤ S := hr.1.1.2
  have hzr : z r = 0 := hr.1.2
  have hr2' : 2 < r := lt_of_le_of_ne hr2 (by intro h; subst r; linarith)
  refine ⟨r, hr2', hzr, ?_⟩
  intro s hs
  by_cases hs2 : s ≤ 2
  · exact hi s ⟨hs.1, hs2⟩
  · by_contra h
    have hz : z s ≤ 0 := le_of_not_gt h
    have hcs : ContinuousOn z (Icc 2 s) := hc.mono (by intro t ht; change 1 ≤ t; linarith [ht.1])
    obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc' (le_of_not_ge hs2) hcs ⟨hz, h2.le⟩
    have htr : r ≤ t := hr.2 ⟨⟨ht.1, by linarith [ht.2, hs.2]⟩, hzt⟩
    linarith [ht.2, hs.2]

theorem no_first_zero {a c : ℝ → ℝ} {r : ℝ} (hr : 2 < r)
    (ha : ContinuousOn a (Ici 1)) (har : a r = 0)
    (hcprev : ∀ s ∈ Ico 1 r, 0 < c s)
    (hsum : ∀ s, 1 ≤ s → 0 < a s + c s)
    (hd : ∀ s, 2 < s → HasDerivAt (fun t => t * a t) (-c (s - 1)) s)
    (hlim : Tendsto a atTop (𝓝 0)) : False := by
  let b : ℝ → ℝ := fun s => -a s
  have hbc : ContinuousOn b (Ici r) := ha.neg.mono (by intro t ht; change 1 ≤ t; exact le_trans (by linarith) ht)
  have hbder : ∀ s, 2 < s → HasDerivAt (fun t => t * b t) (c (s - 1)) s := by
    intro s hs
    convert! (hd s hs).neg using 1 <;> simp [b]
    rfl
  have hbi : ∀ s ∈ Ioc r (r + 1), 0 < b s := by
    intro s hs
    have hm : StrictMonoOn (fun t => t * b t) (Icc r s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuousOn_id.mul (hbc.mono (fun _ ht => ht.1)))
      intro t ht
      rw [interior_Icc] at ht
      change 0 < deriv (fun t => t * b t) t
      rw [(hbder t (by linarith [ht.1])).deriv]
      exact hcprev _ ⟨by linarith [ht.1], by linarith [ht.2, hs.2]⟩
    have hmass := hm ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1
    have hbr : b r = 0 := by simp [b, har]
    change r * b r < s * b s at hmass
    rw [hbr, mul_zero] at hmass
    exact (mul_pos_iff_of_pos_left (by linarith [hs.1] : 0 < s)).mp hmass
  apply feedback_not_tendsto_zero (d := fun s => a s + c s) (by linarith) hbc
    (by simp [b, har]) hbi (fun s hs => hsum s (by linarith)) ?_
  · simpa only [b, neg_zero] using hlim.neg
  · intro s hs
    convert! hbder s (by linarith) using 1
    dsimp [b]
    ring

theorem paired_pos {a c : ℝ → ℝ}
    (ha : ContinuousOn a (Ici 1)) (hc : ContinuousOn c (Ici 1))
    (hai : ∀ s ∈ Icc 1 2, 0 < a s) (hci : ∀ s ∈ Icc 1 2, 0 < c s)
    (hsum : ∀ s, 1 ≤ s → 0 < a s + c s)
    (hda : ∀ s, 2 < s → HasDerivAt (fun t => t * a t) (-c (s - 1)) s)
    (hdc : ∀ s, 2 < s → HasDerivAt (fun t => t * c t) (-a (s - 1)) s)
    (hla : Tendsto a atTop (𝓝 0)) (hlc : Tendsto c atTop (𝓝 0)) :
    ∀ s, 1 ≤ s → 0 < a s ∧ 0 < c s := by
  intro S hS
  by_contra h
  have hbad : min (a S) (c S) ≤ 0 := by
    exact le_of_not_gt (fun hpos => h (lt_min_iff.mp hpos))
  obtain ⟨r, hr, hzero, hpre⟩ := first_zero_of_nonpos (ha.inf hc)
    (fun s hs => lt_min (hai s hs) (hci s hs)) hS hbad
  by_cases harc : a r ≤ c r
  · have har : a r = 0 := by simpa only [min_eq_left harc] using hzero
    exact no_first_zero hr ha har (fun s hs => (lt_min_iff.mp (hpre s hs)).2) hsum hda hla
  · have hcr : c r = 0 := by simpa only [min_eq_right (le_of_not_ge harc)] using hzero
    exact no_first_zero hr hc hcr (fun s hs => (lt_min_iff.mp (hpre s hs)).1)
      (fun s hs => by simpa only [add_comm] using hsum s hs) hdc hlc

end NumberTheoryLean.PairedDeficitPositivity

end

end Erdos970

end OAI

/-
This file has been adapted from an external source.
An attribution header has been generated because the source file did not contain a copyright header.
The applicable license information is stated below.
-/

/-
Generated attribution header: the source file did not contain a copyright header.
This file is adapted from PrimeNumberTheoremAnd.IEANTN.PVIdentity.
Source: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/c39a751132c88b6e8080b74c74023fd95b3d8be0/PrimeNumberTheoremAnd/IEANTN/PVIdentity.lean
License: Apache License 2.0.

This code has been modified.
-/

namespace OAI

namespace Erdos970

section

open Real Set MeasureTheory Filter Topology Finset
open scoped NNReal ENNReal

lemma integrableOn_one_sub_exp_neg_div :
    IntegrableOn (fun t => (1 - exp (-t)) / t) (Ioc 0 1) := by

  have h_bound : ∀ t ∈ Set.Ioc 0 1, (1 - Real.exp (-t)) / t ≤ 1 := by
    exact fun t ht => by rw [ div_le_iff₀ ht.1 ] ; linarith [ Real.add_one_le_exp ( -t ) ] ;
  refine' MeasureTheory.Integrable.mono' _ _ _;
  exacts [ fun t => 1, by norm_num, by exact Measurable.aestronglyMeasurable ( by exact Measurable.div ( measurable_const.sub ( Real.continuous_exp.measurable.comp ( measurable_neg ) ) ) measurable_id' ), Filter.eventually_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioc ) fun t ht => by rw [ Real.norm_of_nonneg ( div_nonneg ( sub_nonneg.2 <| Real.exp_le_one_iff.2 <| by linarith [ ht.1, ht.2 ] ) ht.1.le ) ] ; exact h_bound t ht ]

lemma integrableOn_exp_neg_div_Ioi :
    IntegrableOn (fun t => exp (-t) / t) (Ioi 1) := by

  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 1) := by
    exact MeasureTheory.IntegrableOn.mono_set ( by exact MeasureTheory.integrable_of_integral_eq_one ( by simpa using integral_exp_neg_Ioi_zero ) ) ( Set.Ioi_subset_Ioi zero_le_one );
  refine' h_integrable.mono' _ _;
  · exact ContinuousOn.aestronglyMeasurable ( fun t ht => ContinuousAt.continuousWithinAt ( by exact ContinuousAt.div ( ContinuousAt.rexp ( continuousAt_id.neg ) ) continuousAt_id ( by linarith [ ht.out ] ) ) ) measurableSet_Ioi;
  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx using by rw [ Real.norm_of_nonneg ( div_nonneg ( Real.exp_pos _ |> le_of_lt ) ( by linarith [ hx.out ] ) ) ] ; exact div_le_self ( Real.exp_pos _ |> le_of_lt ) ( by linarith [ hx.out ] ) ;

lemma tendsto_integral_one_sub_exp_neg_div :
    Tendsto (fun ε => ∫ t in ε..1, (1 - exp (-t)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0:ℝ)..1, (1 - exp (-t)) / t)) := by

  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => (1 - Real.exp (-t)) / t) (Set.Ioc 0 1) := by
    exact integrableOn_one_sub_exp_neg_div;

  have h_cont : ContinuousOn (fun ε => ∫ t in (ε)..1, (1 - Real.exp (-t)) / t) (Set.Icc 0 1) := by
    have h_cont : ContinuousOn (fun ε => ∫ t in (1 : ℝ)..ε, (1 - Real.exp (-t)) / t) (Set.Icc 0 1) := by
      intro ε hε; apply_rules [ intervalIntegral.continuousWithinAt_primitive ] ; aesop;
      rw [ intervalIntegrable_iff_integrableOn_Ioc_of_le ] <;> aesop;
    exact ContinuousOn.congr ( h_cont.fun_neg ) fun x hx => by rw [ ← intervalIntegral.integral_symm ] ;
  have := h_cont 0 ( by norm_num );
  convert this.tendsto.mono_left _ using 2 ; norm_num [ Set.Ioi_subset_Ici_self ];
  exact nhdsWithin_mono _ <| Set.Ioi_subset_Ici_self

lemma eulerMascheroni_eq_integral :
    eulerMascheroniConstant =
      (∫ t in (0:ℝ)..1, (1 - exp (-t)) / t) - ∫ t in Ioi (1:ℝ), exp (-t) / t := by

  have h_gamma_deriv : Real.eulerMascheroniConstant = -∫ t in Set.Ioi 0, Real.exp (-t) * Real.log t := by
    have h_gamma_deriv : deriv Real.Gamma 1 = ∫ t in Set.Ioi 0, Real.exp (-t) * Real.log t := by

      have h_gamma_deriv : deriv Real.Gamma 1 = ∫ t in Set.Ioi 0, t^0 * Real.exp (-t) * Real.log t := by
        have h_def : ∀ s > 0, Real.Gamma s = ∫ t in Set.Ioi 0, t^(s-1) * Real.exp (-t) := by
          exact fun s hs => by rw [ Real.Gamma_eq_integral hs ] ; congr; ext; ring;

        have h_dominated : Filter.Tendsto (fun h => ∫ t in Set.Ioi 0, (t^h - 1) / h * Real.exp (-t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ t in Set.Ioi 0, Real.log t * Real.exp (-t))) := by

          have h_dominate : ∀ h ∈ Set.Ioo 0 1, ∀ t ∈ Set.Ioi 0, abs ((t^h - 1) / h * Real.exp (-t)) ≤ abs (Real.log t) * Real.exp (-t) * (t + 1) := by
            intros h hh t ht
            have h_abs : abs ((t^h - 1) / h) ≤ abs (Real.log t) * (t + 1) := by

              obtain ⟨c, hc⟩ : ∃ c ∈ Set.Ioo 0 h, t^h - 1 = h * t^c * Real.log t := by

                have h_mean_value : ∃ c ∈ Set.Ioo 0 h, deriv (fun x => t^x) c = (t^h - 1) / h := by
                  have := exists_deriv_eq_slope ( f := fun x => t ^ x ) hh.1;
                  simpa using this ( continuousOn_of_forall_continuousAt fun x hx => by exact ContinuousAt.rpow continuousAt_const continuousAt_id <| Or.inl <| by linarith [ ht.out ] ) ( fun x hx => by exact DifferentiableAt.differentiableWithinAt <| by exact DifferentiableAt.rpow ( differentiableAt_const _ ) differentiableAt_id <| by linarith [ ht.out ] );
                norm_num [ Real.rpow_def_of_pos ht, mul_assoc, mul_comm, mul_left_comm ] at *;
                exact h_mean_value.imp fun x hx => ⟨ hx.1, by rw [ hx.2, mul_div_cancel₀ _ hh.1.ne' ] ⟩;
              by_cases h_zero : h = 0 <;> simp_all +decide [ abs_mul, mul_assoc, mul_comm ];
              by_cases h₂ : t ≤ 1;
              · exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.rpow_nonneg ht.le _ ) ] ; exact le_trans ( Real.rpow_le_one ht.le h₂ ( by linarith ) ) ( by linarith ) ) ( abs_nonneg _ );
              · exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.rpow_nonneg ht.le _ ) ] ; exact le_trans ( Real.rpow_le_rpow_of_exponent_le ( by linarith ) ( show c ≤ 1 by linarith ) ) ( by norm_num ) ) ( abs_nonneg _ );
            rw [ abs_mul, abs_of_nonneg ( Real.exp_pos _ |> LT.lt.le ) ] ; nlinarith [ Real.exp_pos ( -t ) ];

          have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t) * (t + 1)) (Set.Ioi 0) := by
            have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t) * t) (Set.Ioi 0) := by
              have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * abs (Real.log t)) (Set.Ioi 0) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * abs (Real.log t)) (Set.Ioc 0 1) := by
                  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * abs (Real.log t)) (Set.Ioc 0 1) := by
                    have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.log t) (Set.Ioc 0 1) := by
                      exact Continuous.integrableOn_Ioc ( Real.continuous_mul_log );
                    refine' h_integrable.norm.congr _;
                    filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by rw [ Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1.le ] ;
                  refine' h_integrable.mono' _ _;
                  · exact MeasureTheory.AEStronglyMeasurable.mul ( MeasureTheory.AEStronglyMeasurable.mul ( measurable_id.aestronglyMeasurable ) ( Real.continuous_exp.comp_aestronglyMeasurable ( measurable_neg.aestronglyMeasurable ) ) ) ( Real.measurable_log.norm.aestronglyMeasurable );
                  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by rw [ Real.norm_of_nonneg ( mul_nonneg ( mul_nonneg ht.1.le ( Real.exp_nonneg _ ) ) ( abs_nonneg _ ) ) ] ; exact mul_le_mul_of_nonneg_right ( mul_le_of_le_one_right ht.1.le ( Real.exp_le_one_iff.mpr ( neg_nonpos.mpr ht.1.le ) ) ) ( abs_nonneg _ ) ;
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * abs (Real.log t)) (Set.Ioi 1) := by
                  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * t) (Set.Ioi 1) := by
                    have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t^2 * Real.exp (-t)) (Set.Ioi 1) := by
                      have h_gamma : ∫ t in Set.Ioi 0, t^2 * Real.exp (-t) = Real.Gamma 3 := by
                        rw [ h_def ] <;> norm_num;
                      exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by contrapose! h_gamma; rw [ MeasureTheory.integral_undef h_gamma ] ; positivity ) ) ( Set.Ioi_subset_Ioi zero_le_one );
                    exact h_integrable.congr_fun ( fun x hx => by ring ) measurableSet_Ioi;
                  refine' h_integrable.mono' _ _;
                  · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( measurable_id.mul ( Real.continuous_exp.measurable.comp measurable_neg ) ) ( Real.measurable_log.norm ) );
                  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_of_nonneg ( mul_nonneg ( mul_nonneg ( by linarith [ ht.out ] ) ( Real.exp_nonneg _ ) ) ( abs_nonneg _ ) ) ] ; exact mul_le_mul_of_nonneg_left ( by rw [ abs_of_nonneg ( Real.log_nonneg ( by linarith [ ht.out ] ) ) ] ; exact le_trans ( Real.log_le_sub_one_of_pos ( by linarith [ ht.out ] ) ) ( by linarith [ ht.out ] ) ) ( mul_nonneg ( by linarith [ ht.out ] ) ( Real.exp_nonneg _ ) ) ;
                convert MeasureTheory.IntegrableOn.union ‹IntegrableOn ( fun t : ℝ => t * Real.exp ( -t ) * |log t| ) ( Set.Ioc 0 1 ) volume› ‹IntegrableOn ( fun t : ℝ => t * Real.exp ( -t ) * |log t| ) ( Set.Ioi 1 ) volume› using 1 ; norm_num;
              exact h_integrable.congr_fun ( fun x hx => by ring ) measurableSet_Ioi;
            have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t)) (Set.Ioi 0) := by
              have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t)) (Set.Ioc 0 1) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t)) (Set.Ioc 0 1) := by
                  have h_integrable : ∫ t in Set.Ioc 0 1, abs (Real.log t) = 1 := by
                    rw [ MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => abs_of_nonpos ( Real.log_nonpos hx.1.le hx.2 ), ← intervalIntegral.integral_of_le ] <;> norm_num;
                  exact ( by contrapose! h_integrable; rw [ MeasureTheory.integral_undef h_integrable ] ; norm_num );
                refine' h_integrable.mono' _ _;
                · exact MeasureTheory.AEStronglyMeasurable.mul ( h_integrable.aestronglyMeasurable ) ( Continuous.aestronglyMeasurable ( by continuity ) );
                · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by simpa [ abs_mul ] using mul_le_mul_of_nonneg_left ( Real.exp_le_one_iff.mpr <| neg_nonpos.mpr ht.1.le ) <| abs_nonneg <| Real.log t;
              have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t)) (Set.Ioi 1) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Set.Ioi 1) := by
                  have := @integral_rpow_mul_exp_neg_rpow 1;
                  specialize @this 1 ; norm_num at this;
                  exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact by contrapose! this; rw [ MeasureTheory.integral_undef this ] ; norm_num ) ) ) ) ) ) ( Set.Ioi_subset_Ioi zero_le_one );
                refine' h_integrable.mono' _ _;
                · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( Real.measurable_log.norm ) ( Real.continuous_exp.measurable.comp measurable_neg ) );
                · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_of_nonneg ( by positivity ) ] ; exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.log_nonneg ht.out.le ) ] ; exact le_trans ( Real.log_le_sub_one_of_pos ( by linarith [ ht.out ] ) ) ( by linarith [ ht.out ] ) ) ( by positivity ) ;
              convert MeasureTheory.IntegrableOn.union ‹IntegrableOn ( fun t : ℝ => |Real.log t| * Real.exp ( -t ) ) ( Set.Ioc 0 1 ) volume› ‹IntegrableOn ( fun t : ℝ => |Real.log t| * Real.exp ( -t ) ) ( Set.Ioi 1 ) volume› using 1 ; norm_num;
            simp_all +decide [ mul_add ];
            exact MeasureTheory.Integrable.add ‹_› ‹_›;
          refine' MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ _ _ _ _;
          refine' fun t => |Real.log t| * Real.exp ( -t ) * ( t + 1 );
          · filter_upwards [ self_mem_nhdsWithin ] with n hn using Measurable.aestronglyMeasurable ( by exact Measurable.mul ( Measurable.div_const ( by exact Measurable.sub ( measurable_id.pow_const _ ) measurable_const ) _ ) ( Real.continuous_exp.measurable.comp measurable_neg ) );
          · filter_upwards [ Ioo_mem_nhdsGT zero_lt_one ] with h hh using Filter.eventually_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioi ) fun t ht => h_dominate h hh t ht;
          · exact h_integrable;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht;
            refine' Filter.Tendsto.mul _ tendsto_const_nhds;
            simpa [ div_eq_inv_mul, Real.rpow_def_of_pos ht ] using HasDerivAt.tendsto_slope_zero_right ( HasDerivAt.sub ( HasDerivAt.exp ( HasDerivAt.const_mul ( Real.log t ) ( hasDerivAt_id 0 ) ) ) ( hasDerivAt_const 0 1 ) );

        have h_deriv : Filter.Tendsto (fun h => (Real.Gamma (1 + h) - Real.Gamma 1) / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv Real.Gamma 1)) := by
          have h_deriv : HasDerivAt Real.Gamma (deriv Real.Gamma 1) 1 := by
            exact DifferentiableAt.hasDerivAt ( Real.differentiableAt_Gamma fun m => by linarith );
          simpa [ div_eq_inv_mul ] using h_deriv.tendsto_slope_zero_right;

        have h_gamma_def : ∀ h > 0, (Real.Gamma (1 + h) - Real.Gamma 1) / h = ∫ t in Set.Ioi 0, (t^h - 1) / h * Real.exp (-t) := by
          intro h hh; rw [ h_def ( 1 + h ) ( by linarith ), h_def 1 zero_lt_one ] ; simp +decide [ sub_mul, div_mul_eq_mul_div, MeasureTheory.integral_div ] ;
          rw [ MeasureTheory.integral_sub ] <;> norm_num [ integral_exp_Iic ];
          · have := @integral_rpow_mul_exp_neg_rpow 1;
            exact ( by have := @this h ( by norm_num ) ( by linarith ) ; exact ( by contrapose! this; rw [ MeasureTheory.integral_undef ( by aesop ) ] ; positivity ) );
          · exact MeasureTheory.integrable_of_integral_eq_one ( by simpa using integral_exp_neg_Ioi_zero );
        simpa [ mul_assoc, mul_comm, mul_left_comm ] using tendsto_nhds_unique h_deriv ( h_dominated.congr' <| Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx => h_gamma_def x hx ▸ rfl );
      aesop;
    rw [ ← h_gamma_deriv, Real.eulerMascheroniConstant_eq_neg_deriv ];

  have h_split : ∫ t in Set.Ioi 0, Real.exp (-t) * Real.log t = (∫ t in Set.Ioc 0 1, Real.exp (-t) * Real.log t) + (∫ t in Set.Ioi 1, Real.exp (-t) * Real.log t) := by
    rw [ ← MeasureTheory.setIntegral_union ] <;> norm_num;
    · have h_integrable : MeasureTheory.IntegrableOn (fun t => Real.log t) (Set.Ioc 0 1) := by
        rw [ ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one ];
        norm_num +zetaDelta at *;
      refine' h_integrable.norm.mono' _ _;
      · exact MeasureTheory.AEStronglyMeasurable.mul ( Continuous.aestronglyMeasurable ( by continuity ) ) h_integrable.aestronglyMeasurable;
      · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx using by rw [ norm_mul, Real.norm_of_nonneg ( Real.exp_pos _ |> le_of_lt ) ] ; exact mul_le_of_le_one_left ( norm_nonneg _ ) ( Real.exp_le_one_iff.mpr <| by linarith [ hx.1, hx.2 ] ) ;
    ·
      have h_conv : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t) * t) (Set.Ioi 1) := by
        have h_integrable : ∫ t in Set.Ioi 0, Real.exp (-t) * t = Real.Gamma 2 := by
          rw [ Real.Gamma_eq_integral ] <;> norm_num;
        exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by contrapose! h_integrable; rw [ MeasureTheory.integral_undef h_integrable ] ; positivity ) ) ( Set.Ioi_subset_Ioi zero_le_one );
      refine' h_conv.mono' _ _;
      · exact ContinuousOn.aestronglyMeasurable ( fun t ht => ContinuousAt.continuousWithinAt ( by exact ContinuousAt.mul ( ContinuousAt.rexp ( continuousAt_id.neg ) ) ( Real.continuousAt_log ( by linarith [ ht.out ] ) ) ) ) measurableSet_Ioi;
      · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_eq_abs, abs_of_nonneg ( mul_nonneg ( Real.exp_pos _ |> le_of_lt ) ( Real.log_nonneg ht.out.le ) ) ] ; exact mul_le_mul_of_nonneg_left ( le_trans ( Real.log_le_sub_one_of_pos ( zero_lt_one.trans ht.out ) ) ( by linarith ) ) ( Real.exp_pos _ |> le_of_lt ) ;

  have h_log_zero_one : ∫ t in Set.Ioc 0 1, Real.exp (-t) * Real.log t = -∫ t in Set.Ioc 0 1, ∫ s in t..1, Real.exp (-t) / s := by
    have h_log_zero_one : ∀ t ∈ Set.Ioc 0 1, Real.log t = -∫ s in t..1, 1 / s := by
      intro t ht; rw [ integral_one_div_of_pos ] <;> aesop;
    rw [ ← MeasureTheory.integral_neg ] ; exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => by rw [ h_log_zero_one x hx ] ; simp +decide [ div_eq_mul_inv, mul_comm ] ;

  have h_fubini : ∫ t in Set.Ioc 0 1, ∫ s in t..1, Real.exp (-t) / s = ∫ s in Set.Ioc 0 1, ∫ t in Set.Ioc 0 s, Real.exp (-t) / s := by
    have h_fubini : ∫ t in Set.Ioc 0 1, ∫ s in t..1, Real.exp (-t) / s = ∫ t in Set.Ioc 0 1, ∫ s in Set.Ioc 0 1, (if t ≤ s then Real.exp (-t) / s else 0) := by
      refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => _;
      rw [ ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
      rw [ intervalIntegral.integral_of_le ht.2 ];
      rw [ ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
      grind;
    rw [ h_fubini, ← MeasureTheory.integral_integral_swap ];
    · norm_num [ ← MeasureTheory.integral_indicator, Set.indicator_apply ];
      grind +splitImp;
    · rw [ MeasureTheory.integrable_prod_iff ];
      · field_simp;
        constructor;
        · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx;
          refine' MeasureTheory.Integrable.indicator _ _;
          · exact Continuous.integrableOn_Ioc ( by exact Continuous.div_const ( Real.continuous_exp.comp <| ContinuousNeg.continuous_neg ) _ );
          · exact measurableSet_Iic;
        · refine' MeasureTheory.Integrable.congr _ _;
          use fun x => ∫ y in Set.Ioc 0 x, Real.exp ( -y ) / x;
          ·
            have h_inner : ∀ x ∈ Set.Ioc 0 1, ∫ y in Set.Ioc 0 x, Real.exp (-y) / x = (1 - Real.exp (-x)) / x := by
              intro x hx; rw [ ← intervalIntegral.integral_of_le hx.1.le ] ; norm_num [ intervalIntegral.integral_comp_neg ] ;
            rw [ MeasureTheory.integrable_congr ( Filter.eventuallyEq_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioc ) fun x hx => h_inner x hx ) ];
            refine' MeasureTheory.Integrable.mono' _ _ _;
            refine' fun x => 1;
            · norm_num;
            · exact ContinuousOn.aestronglyMeasurable ( fun x hx => ContinuousAt.continuousWithinAt ( by exact ContinuousAt.div ( continuousAt_const.sub ( Real.continuous_exp.continuousAt.comp ( ContinuousAt.neg continuousAt_id ) ) ) continuousAt_id ( ne_of_gt hx.1 ) ) ) measurableSet_Ioc;
            · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx using by rw [ Real.norm_of_nonneg ( div_nonneg ( sub_nonneg.2 <| Real.exp_le_one_iff.2 <| by linarith [ hx.1, hx.2 ] ) hx.1.le ) ] ; exact div_le_one_of_le₀ ( by linarith [ hx.1, hx.2, Real.add_one_le_exp ( -x ) ] ) hx.1.le;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx;
            rw [ ← MeasureTheory.integral_indicator, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
            congr with y ; split_ifs <;> norm_num;
            · rw [ abs_of_nonneg ( div_nonneg ( Real.exp_nonneg _ ) hx.1.le ) ];
            · grind +revert;
            · grind;
            · aesop;
      · exact Measurable.aestronglyMeasurable ( by exact Measurable.ite ( measurableSet_le measurable_snd measurable_fst ) ( by exact Measurable.div ( Real.continuous_exp.measurable.comp ( measurable_neg.comp measurable_snd ) ) measurable_fst ) measurable_const );

  have h_log_one_infty : ∫ t in Set.Ioi 1, Real.exp (-t) * Real.log t = ∫ t in Set.Ioi 1, ∫ s in (1 : ℝ)..t, Real.exp (-t) / s := by
    refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => _;
    norm_num [ div_eq_mul_inv, ht.out.le ];

  have h_fubini_one_infty : ∫ t in Set.Ioi 1, ∫ s in (1 : ℝ)..t, Real.exp (-t) / s = ∫ s in Set.Ioi 1, ∫ t in Set.Ioi s, Real.exp (-t) / s := by
    have h_fubini_one_infty : ∫ t in Set.Ioi 1, ∫ s in (1 : ℝ)..t, Real.exp (-t) / s = ∫ s in Set.Ioi 1, ∫ t in Set.Ioi 1, Real.exp (-t) / s * (if s ≤ t then 1 else 0) := by
      rw [ ← MeasureTheory.integral_integral_swap ];
      · refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => _;
        rw [ intervalIntegral.integral_of_le ht.out.le, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
        rw [ ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
        simp only [ ← ite_and ];
      · rw [ MeasureTheory.integrable_prod_iff ];
        · constructor;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht;

            have h_integrable : MeasureTheory.IntegrableOn (fun y => Real.exp (-t) / y) (Set.Ioc 1 t) := by
              exact ContinuousOn.integrableOn_Icc ( by exact continuousOn_of_forall_continuousAt fun x hx => ContinuousAt.div continuousAt_const continuousAt_id <| by linarith [ hx.1 ] ) |> fun h => h.mono_set <| Set.Ioc_subset_Icc_self;
            rw [ ← MeasureTheory.integrable_indicator_iff ( measurableSet_Ioc ) ] at h_integrable;
            rw [ MeasureTheory.integrable_congr ];
            convert h_integrable.restrict;
            filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with y hy using by rw [ Set.indicator_apply ] ; aesop;
          · refine' MeasureTheory.Integrable.congr _ _;
            use fun x => ∫ y in Set.Ioc 1 x, Real.exp ( -x ) / y;
            ·
              have h_inner : ∀ x ∈ Set.Ioi 1, ∫ y in Set.Ioc 1 x, Real.exp (-x) / y = Real.exp (-x) * Real.log x := by
                intro x hx; rw [ ← intervalIntegral.integral_of_le hx.out.le ] ; norm_num [ div_eq_mul_inv, hx.out.le ] ;
              rw [ MeasureTheory.integrable_congr ( Filter.eventuallyEq_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioi ) h_inner ) ];
              have h_integrable : MeasureTheory.IntegrableOn (fun x => Real.exp (-x) * x) (Set.Ioi 1) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun x => Real.exp (-x) * x) (Set.Ioi 0) := by
                  have h_integrable : ∫ x in Set.Ioi 0, Real.exp (-x) * x = Real.Gamma 2 := by
                    rw [ Real.Gamma_eq_integral ] <;> norm_num;
                  exact ( by contrapose! h_integrable; rw [ MeasureTheory.integral_undef h_integrable ] ; positivity );
                exact h_integrable.mono_set <| Set.Ioi_subset_Ioi zero_le_one;
              refine' h_integrable.mono' _ _;
              · exact MeasureTheory.AEStronglyMeasurable.mul ( Continuous.aestronglyMeasurable ( by continuity ) ) ( Real.measurable_log.aestronglyMeasurable );
              · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx using by rw [ Real.norm_of_nonneg ( mul_nonneg ( Real.exp_pos _ |> le_of_lt ) ( Real.log_nonneg hx.out.le ) ) ] ; exact mul_le_mul_of_nonneg_left ( le_trans ( Real.log_le_sub_one_of_pos ( zero_lt_one.trans hx.out ) ) ( by linarith ) ) ( Real.exp_pos _ |> le_of_lt ) ;
            · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx;
              rw [ ← MeasureTheory.integral_indicator, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
              congr with y ; split_ifs <;> norm_num;
              · rw [ abs_of_nonneg ( div_nonneg ( Real.exp_nonneg _ ) ( by linarith ) ) ];
              · linarith;
              · grind +revert;
              · grind +qlia;
        · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( by exact Measurable.mul ( Real.continuous_exp.measurable.comp ( measurable_neg.comp measurable_fst ) ) ( measurable_snd.inv ) ) ( by exact Measurable.ite ( measurableSet_le measurable_snd measurable_fst ) measurable_const measurable_const ) );
    rw [ h_fubini_one_infty ];
    refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => _;
    rw [ ← MeasureTheory.integral_indicator ( measurableSet_Ioi ), ← MeasureTheory.integral_indicator ( measurableSet_Ioi ) ];
    simp +decide [ Set.indicator ];
    rw [ ← MeasureTheory.integral_congr_ae ];
    filter_upwards [ MeasureTheory.measure_eq_zero_iff_ae_notMem.mp ( MeasureTheory.measure_singleton s ) ] with x hx using by split_ifs <;> cases lt_or_gt_of_ne hx <;> linarith [ hs.out ] ;
  simp_all +decide [ div_eq_mul_inv, ← intervalIntegral.integral_of_le zero_le_one ];
  rw [ intervalIntegral.integral_of_le zero_le_one ] ; norm_num [ MeasureTheory.integral_mul_const, integral_exp_neg_Ioi ] ; ring_nf;
  norm_num [ integral_exp_Iic, ← intervalIntegral.integral_of_le zero_le_one ] ; ring_nf;
  rw [ intervalIntegral.integral_of_le zero_le_one ] ; rw [ MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => by rw [ ← intervalIntegral.integral_of_le hx.1.le ] ] ; norm_num [ intervalIntegral.integral_comp_neg ] ; ring_nf;
  rw [ intervalIntegral.integral_of_le zero_le_one ]

end

end Erdos970

end OAI

namespace OAI

namespace Erdos970

section

open Real Set MeasureTheory Filter Topology
open scoped Interval

namespace ErdosAverageCertificates

noncomputable section

theorem exponentialIntegral_log_limit :
    Tendsto
      (fun s : ℝ ↦ Real.log s +
        ∫ t in Set.Ioi s, Real.exp (-t) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-Real.eulerMascheroniConstant)) := by
  have hbase := tendsto_integral_one_sub_exp_neg_div
  have htail : Tendsto
      (fun _s : ℝ ↦ ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / t)) :=
    tendsto_const_nhds
  have hlim := hbase.neg.add htail
  have htarget :
      -(∫ t in (0 : ℝ)..1, (1 - Real.exp (-t)) / t) +
          ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / t =
        -Real.eulerMascheroniConstant := by
    rw [eulerMascheroni_eq_integral]
    ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with s hs0 hs1
  have hs : 0 < s := hs0
  have hsle : s ≤ 1 := hs1.le
  have hfinite : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-t) / t) volume s 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · exact (continuous_exp.comp continuous_neg).continuousOn
    · exact continuousOn_id
    · intro t ht
      have ht' := Set.mem_uIcc.mp ht
      rcases ht' with ht' | ht'
      · change t ≠ 0
        linarith
      · change t ≠ 0
        linarith
  have hone : IntervalIntegrable (fun t : ℝ ↦ 1 / t) volume s 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro t ht
    have ht' := Set.mem_uIcc.mp ht
    rcases ht' with ht' | ht'
    · change t ≠ 0
      linarith
    · change t ≠ 0
      linarith
  have hsplitSet : Set.Ioi s = Set.Ioc s 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi hsle).symm
  have hdisj : Disjoint (Set.Ioc s 1) (Set.Ioi 1) :=
    Set.Ioc_disjoint_Ioi_same
  have htailInt : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) / t) (Set.Ioi 1) :=
    integrableOn_exp_neg_div_Ioi
  have hfiniteOn : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) / t) (Set.Ioc s 1) := by
    rwa [← intervalIntegrable_iff_integrableOn_Ioc_of_le hsle]
  rw [hsplitSet, setIntegral_union hdisj measurableSet_Ioi hfiniteOn htailInt]
  have hlog : (∫ t in s..1, (1 : ℝ) / t) = -Real.log s := by
    simp_rw [one_div]
    rw [integral_inv_of_pos hs one_pos]
    rw [Real.log_div one_ne_zero hs.ne']
    simp
  have hsub :
      (∫ t in s..1, (1 - Real.exp (-t)) / t) =
        (∫ t in s..1, (1 : ℝ) / t) -
          ∫ t in s..1, Real.exp (-t) / t := by
    rw [← intervalIntegral.integral_sub hone hfinite]
    congr 1
    funext t
    ring
  rw [hsub, hlog]
  rw [← intervalIntegral.integral_of_le hsle]
  ring

theorem exponentialIntegral_exp_limit :
    Tendsto
      (fun s : ℝ ↦ s * Real.exp
        (∫ t in Set.Ioi s, Real.exp (-t) / t))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
  have h := (continuous_exp.tendsto
    (-Real.eulerMascheroniConstant)).comp exponentialIntegral_log_limit
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change Real.exp (Real.log s +
      ∫ t in Set.Ioi s, Real.exp (-t) / t) = _
  rw [Real.exp_add, Real.exp_log hs]

theorem laplace_final_value_of_tendsto
    (f : ℝ → ℝ) (L C : ℝ)
    (hf : Measurable f) (hC : 0 ≤ C)
    (hbound : ∀ u : ℝ, 1 ≤ u → |f u| ≤ C)
    (hlim : Tendsto f atTop (nhds L)) :
    Tendsto
      (fun s : ℝ ↦ s * ∫ u in Set.Ioi 1, f u * Real.exp (-s * u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  let F : ℝ → ℝ → ℝ := fun s t ↦
    (Set.Ioi s).indicator (fun t ↦ f (t / s) * Real.exp (-t)) t
  let G : ℝ → ℝ := fun t ↦
    (Set.Ioi (0 : ℝ)).indicator (fun t ↦ L * Real.exp (-t)) t
  let B : ℝ → ℝ := fun t ↦
    (Set.Ioi (0 : ℝ)).indicator (fun t ↦ C * Real.exp (-t)) t
  have hBint : Integrable B := by
    have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) :=
      integrableOn_exp_neg_Ioi 0
    have hmul : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-t)) (Set.Ioi 0) :=
      hexp.const_mul C
    simpa [B, integrable_indicator_iff measurableSet_Ioi] using hmul
  have hFmeas : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
      AEStronglyMeasurable (F s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    have hcomp : Measurable (fun t : ℝ ↦ f (t / s)) :=
      hf.comp (measurable_id.div_const s)
    have hprod : Measurable (fun t : ℝ ↦
        f (t / s) * Real.exp (-t)) :=
      hcomp.mul ((continuous_exp.comp continuous_neg).measurable)
    exact hprod.aestronglyMeasurable.indicator measurableSet_Ioi
  have hFbound : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ᵐ t : ℝ, ‖F s t‖ ≤ B t := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards with t
    by_cases hst : s < t
    · have hs0 : 0 < s := hs
      have ht0 : 0 < t := hs0.trans hst
      have hratio : 1 ≤ t / s := by
        rw [le_div_iff₀ hs0]
        simpa using hst.le
      have hfC := hbound (t / s) hratio
      have hstmem : t ∈ Set.Ioi s := hst
      have htmem : t ∈ Set.Ioi (0 : ℝ) := ht0
      change ‖(Set.Ioi s).indicator
          (fun v ↦ f (v / s) * Real.exp (-v)) t‖ ≤
        (Set.Ioi 0).indicator (fun v ↦ C * Real.exp (-v)) t
      rw [Set.indicator_of_mem hstmem, Set.indicator_of_mem htmem]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hfC (Real.exp_pos _).le
    · have hnot : t ∉ Set.Ioi s := hst
      change ‖(Set.Ioi s).indicator
          (fun v ↦ f (v / s) * Real.exp (-v)) t‖ ≤
        (Set.Ioi 0).indicator (fun v ↦ C * Real.exp (-v)) t
      rw [Set.indicator_of_notMem hnot, norm_zero]
      by_cases ht0 : 0 < t
      · have htmem : t ∈ Set.Ioi (0 : ℝ) := ht0
        rw [Set.indicator_of_mem htmem]
        positivity
      · have htmem : t ∉ Set.Ioi (0 : ℝ) := ht0
        rw [Set.indicator_of_notMem htmem]
  have hFlim : ∀ᵐ t : ℝ,
      Tendsto (fun s : ℝ ↦ F s t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (G t)) := by
    filter_upwards with t
    by_cases ht : 0 < t
    · have hevent : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), s < t :=
        nhdsWithin_le_nhds (Iio_mem_nhds ht)
      have hratio : Tendsto (fun s : ℝ ↦ t / s)
          (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        simpa [div_eq_mul_inv] using
          tendsto_const_nhds.pos_mul_atTop ht tendsto_inv_nhdsGT_zero
      have hfpart := hlim.comp hratio
      have hconst : Tendsto (fun _s : ℝ ↦ Real.exp (-t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-t))) :=
        tendsto_const_nhds
      have hprod := hfpart.mul hconst
      have hprod' : Tendsto
          (fun s : ℝ ↦ f (t / s) * Real.exp (-t))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (L * Real.exp (-t))) := hprod
      have hG : G t = L * Real.exp (-t) := by simp [G, ht]
      rw [hG]
      apply hprod'.congr'
      filter_upwards [hevent] with s hst
      simp [F, hst]
    · have ht0 : t ≤ 0 := le_of_not_gt ht
      have hevent : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < s :=
        self_mem_nhdsWithin
      have hzero : Tendsto (fun _s : ℝ ↦ (0 : ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_const_nhds
      have hzero' : G t = 0 := by simp [G, ht]
      rw [hzero']
      apply hzero.congr'
      filter_upwards [hevent] with s hs
      have hnot : ¬s < t := by linarith
      simp [F, hnot]
  have hint := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    B hFmeas hFbound hBint hFlim
  have hGint : (∫ t : ℝ, G t) = L := by
    have hGset : (∫ t : ℝ, G t) =
        ∫ t in Set.Ioi (0 : ℝ), L * Real.exp (-t) := by
      rw [← integral_indicator measurableSet_Ioi]
    rw [hGset, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  rw [hGint] at hint
  refine hint.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  have hsne : s ≠ 0 := hs0.ne'
  have hscale := integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ f (t / s) * Real.exp (-t)) 1 hs0
  have hscale' :
      (∫ u in Set.Ioi (1 : ℝ), f u * Real.exp (-s * u)) =
        s⁻¹ * ∫ t in Set.Ioi s, f (t / s) * Real.exp (-t) := by
    simpa [hsne, smul_eq_mul] using hscale
  have hFset : (∫ t : ℝ, F s t) =
      ∫ t in Set.Ioi s, f (t / s) * Real.exp (-t) := by
    rw [← integral_indicator measurableSet_Ioi]
  rw [hFset]
  rw [hscale']
  simp [hsne]

end

end ErdosAverageCertificates

end

end Erdos970

end OAI

namespace OAI

namespace Erdos970

section

open Real Set MeasureTheory Filter Topology

namespace ErdosAverageCertificates

noncomputable section

theorem laplace_ode_solution
    {F : ℝ → ℝ}
    (hF : DifferentiableOn ℝ F (Set.Ioi 0))
    (hpos : ∀ s : ℝ, 0 < s → 0 < 1 + F s)
    (hode : ∀ s : ℝ, 0 < s →
      s * deriv F s + Real.exp (-s) * (1 + F s) = 0)
    (hinfty : Tendsto F atTop (nhds 0)) :
    ∀ s : ℝ, 0 < s →
      1 + F s = Real.exp
        (∫ t in Set.Ioi s, Real.exp (-t) / t) := by
  intro s hs
  have hlogDeriv : ∀ x ∈ Set.Ici s,
      HasDerivAt (fun y : ℝ ↦ Real.log (1 + F y))
        (-Real.exp (-x) / x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hs hx
    have hFx : DifferentiableAt ℝ F x :=
      hF.differentiableAt (Ioi_mem_nhds hx0)
    have hinner : HasDerivAt (fun y : ℝ ↦ 1 + F y) (deriv F x) x :=
      hFx.hasDerivAt.const_add 1
    have hlog := (Real.hasDerivAt_log (hpos x hx0).ne').comp x hinner
    have hxne : x ≠ 0 := hx0.ne'
    have hHne : 1 + F x ≠ 0 := (hpos x hx0).ne'
    have hratio : (1 + F x)⁻¹ * deriv F x = -Real.exp (-x) / x := by
      rw [inv_mul_eq_div]
      field_simp [hxne, hHne]
      nlinarith [hode x hx0]
    exact hlog.congr_deriv hratio
  have hlogLim : Tendsto (fun x : ℝ ↦ Real.log (1 + F x))
      atTop (nhds 0) := by
    have hinner : Tendsto (fun x : ℝ ↦ 1 + F x) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.add hinfty)
    change Tendsto (Real.log ∘ fun x : ℝ ↦ 1 + F x) atTop (nhds 0)
    simpa only [Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hinner
  have hneg : ∀ x ∈ Set.Ioi s, -Real.exp (-x) / x ≤ 0 := by
    intro x hx
    have hx0 : 0 < x := hs.trans hx
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) hx0.le
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonpos'
    hlogDeriv hneg hlogLim
  have hlogEq : Real.log (1 + F s) =
      ∫ t in Set.Ioi s, Real.exp (-t) / t := by
    have hrewrite : (fun x : ℝ ↦ -Real.exp (-x) / x) =
        fun x : ℝ ↦ -(Real.exp (-x) / x) := by
      funext x
      ring
    rw [hrewrite, integral_neg] at hint
    linarith
  rw [← hlogEq, Real.exp_log (hpos s hs)]

end

end ErdosAverageCertificates

end

end Erdos970

end OAI

namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.DelayConstruction

open MeasureTheory Filter
open scoped Topology

noncomputable def kernel (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t - 1) / max 1 t

theorem kernel_continuous {f : ℝ → ℝ} (hf : Continuous f) : Continuous (kernel f) := by
  apply Continuous.div (hf.comp (continuous_id.sub continuous_const)) (continuous_const.max continuous_id)
  intro t
  change max (1 : ℝ) t ≠ 0
  have h := le_max_left (1 : ℝ) t
  linarith

noncomputable def stepApprox (σ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun u => 1 + σ * ∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ n) t

theorem stepApprox_continuous (σ : ℝ) (n : ℕ) : Continuous (stepApprox σ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      have hk := kernel_continuous ih
      have hInt : Continuous (fun u : ℝ => ∫ t in (1 : ℝ)..u, kernel (stepApprox σ n) t) :=
        (intervalIntegral.differentiable_integral_of_continuous hk).continuous
      exact continuous_const.add (continuous_const.mul (hInt.comp (continuous_const.max continuous_id)))

theorem stepApprox_succ_stable (σ : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ (n : ℝ) + 1) :
    stepApprox σ (n + 1) u = stepApprox σ n u := by
  induction n generalizing u with
  | zero => simp only [Nat.cast_zero, zero_add] at hu; simp [stepApprox, max_eq_left hu]
  | succ n ih =>
      change 1 + σ * (∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ (n + 1)) t) =
        1 + σ * (∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ n) t)
      apply congrArg (fun I : ℝ => 1 + σ * I)
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (le_max_left (1 : ℝ) u)] at ht
      have hmax : max 1 u ≤ (n : ℝ) + 2 := by
        apply max_le
        · have hn0 := Nat.cast_nonneg (α := ℝ) n
          linarith
        · push_cast at hu
          linarith
      have htbound : t - 1 ≤ (n : ℝ) + 1 := by linarith [ht.2]
      unfold kernel
      rw [ih htbound]

theorem stepApprox_stable (σ : ℝ) {n m : ℕ} (hnm : n ≤ m) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 1) : stepApprox σ m u = stepApprox σ n u := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
      rw [stepApprox_succ_stable σ m, ih]
      have hcast : (n : ℝ) ≤ m := by exact_mod_cast hm
      linarith

noncomputable def delay (σ u : ℝ) : ℝ := stepApprox σ ⌈u⌉₊ u

theorem delay_eq_stepApprox (σ : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ (n : ℝ) + 1) :
    delay σ u = stepApprox σ n u := by
  unfold delay
  have hceil : u ≤ (⌈u⌉₊ : ℝ) + 1 := by have h := Nat.le_ceil u; linarith
  rcases le_total n ⌈u⌉₊ with h | h
  · exact stepApprox_stable σ h hu
  · exact (stepApprox_stable σ h hceil).symm

theorem delay_continuous (σ : ℝ) : Continuous (delay σ) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let n := ⌈u⌉₊ + 1
  have hu : u < (n : ℝ) + 1 := by have h := Nat.le_ceil u; dsimp [n]; push_cast; linarith
  have heq : delay σ =ᶠ[𝓝 u] stepApprox σ n := by
    filter_upwards [Iio_mem_nhds hu] with x hx
    exact delay_eq_stepApprox σ n hx.le
  exact (continuousAt_congr heq).mpr (stepApprox_continuous σ n).continuousAt

theorem delay_initial (σ : ℝ) {u : ℝ} (hu : u ≤ 1) : delay σ u = 1 := by
  rw [delay_eq_stepApprox σ 0 (by simpa using hu)]
  rfl

theorem delay_integral (σ u : ℝ) :
    delay σ u = 1 + σ * ∫ t in (1 : ℝ)..max 1 u, kernel (delay σ) t := by
  let n := ⌈u⌉₊
  have hu : u ≤ (n : ℝ) := Nat.le_ceil u
  rw [delay_eq_stepApprox σ (n + 1) (by push_cast; linarith)]
  change 1 + σ * (∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ n) t) = _
  apply congrArg (fun I : ℝ => 1 + σ * I)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (le_max_left (1 : ℝ) u)] at ht
  have hmax : max 1 u ≤ (n : ℝ) + 1 := max_le (by have hn0 := Nat.cast_nonneg (α := ℝ) n; linarith) (by linarith)
  have htbound : t - 1 ≤ (n : ℝ) + 1 := by linarith [ht.2]
  unfold kernel
  rw [delay_eq_stepApprox σ n htbound]

theorem delay_integral_of_one_le (σ : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    delay σ u = 1 + σ * ∫ t in (1 : ℝ)..u, delay σ (t - 1) / t := by
  rw [delay_integral σ u, max_eq_right hu]
  apply congrArg (fun I : ℝ => 1 + σ * I)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hu] at ht
  simp only [kernel, max_eq_right ht.1]

theorem delay_hasDerivAt (σ : ℝ) {u : ℝ} (hu : 1 < u) :
    HasDerivAt (delay σ) (σ * delay σ (u - 1) / u) u := by
  have hk := kernel_continuous (delay_continuous σ)
  have hInt := intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 1 u)
    hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have hPrim := (hInt.const_mul σ).const_add 1
  have heq : delay σ =ᶠ[𝓝 u] (fun x => 1 + σ * ∫ t in (1 : ℝ)..x, kernel (delay σ) t) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    rw [delay_integral σ x, max_eq_right hx.le]
  have hD := hPrim.congr_of_eventuallyEq heq
  simpa only [kernel, max_eq_right hu.le, mul_div_assoc] using hD

end NumberTheoryLean.DelayConstruction

end

section

namespace NumberTheoryLean.DelayUniqueness

theorem shifted_unique_upto (σ : ℝ) (F G : ℝ → ℝ)
    (hFinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → F u = 1)
    (hGinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → G u = 1)
    (hFrec : ∀ u : ℝ, 2 < u → F u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, F t / t)
    (hGrec : ∀ u : ℝ, 2 < u → G u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, G t / t)
    (n : ℕ) : ∀ u : ℝ, 1 ≤ u → u ≤ (n : ℝ) + 2 → F u = G u := by
  induction n with
  | zero =>
      intro u hu1 hu2
      have hu : u ≤ 2 := by simpa only [Nat.cast_zero, zero_add] using hu2
      rw [hFinit u hu1 hu, hGinit u hu1 hu]
  | succ n ih =>
      intro u hu1 hun
      by_cases hu2 : u ≤ 2
      · rw [hFinit u hu1 hu2, hGinit u hu1 hu2]
      · have hu : 2 < u := lt_of_not_ge hu2
        rw [hFrec u hu, hGrec u hu]
        apply congrArg (fun I : ℝ => 1 + σ * I)
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] at ht
        change F t / t = G t / t
        rw [ih t ht.1 (by push_cast at hun; linarith [ht.2])]

theorem shifted_unique (σ : ℝ) (F G : ℝ → ℝ)
    (hFinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → F u = 1)
    (hGinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → G u = 1)
    (hFrec : ∀ u : ℝ, 2 < u → F u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, F t / t)
    (hGrec : ∀ u : ℝ, 2 < u → G u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, G t / t)
    {u : ℝ} (hu : 1 ≤ u) : F u = G u := by
  apply shifted_unique_upto σ F G hFinit hGinit hFrec hGrec ⌈u⌉₊ u hu
  have h := Nat.le_ceil u
  linarith

end NumberTheoryLean.DelayUniqueness

end

section

namespace NumberTheoryLean.Dickman

open MeasureTheory Filter
open scoped Topology

noncomputable def rho : ℝ → ℝ := DelayConstruction.delay (-1)

theorem rho_continuous : Continuous rho := DelayConstruction.delay_continuous (-1)

theorem rho_initial {u : ℝ} (hu : u ≤ 1) : rho u = 1 := DelayConstruction.delay_initial (-1) hu

theorem rho_hasDerivAt {u : ℝ} (hu : 1 < u) :
    HasDerivAt rho (-rho (u - 1) / u) u := by
  simpa only [rho, neg_one_mul] using DelayConstruction.delay_hasDerivAt (-1) hu

theorem rho_integral {u : ℝ} (hu : 1 ≤ u) :
    rho u = 1 - ∫ t in (1 : ℝ)..u, rho (t - 1) / t := by
  simpa only [rho, neg_one_mul, sub_eq_add_neg] using DelayConstruction.delay_integral_of_one_le (-1) hu

theorem rho_first_interval {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) : rho u = 1 - Real.log u := by
  rw [rho_integral hu1]
  have hInt : (∫ t in (1 : ℝ)..u, rho (t - 1) / t) = ∫ t in (1 : ℝ)..u, 1 / t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hu1] at ht
    change rho (t - 1) / t = 1 / t
    rw [rho_initial (by linarith [ht.2])]
  rw [hInt, integral_one_div_of_pos (by norm_num) (by linarith), div_one]

noncomputable def primitive (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, rho t

theorem primitive_continuous : Continuous primitive :=
  (intervalIntegral.differentiable_integral_of_continuous rho_continuous).continuous

theorem primitive_hasDerivAt (u : ℝ) : HasDerivAt primitive (rho u) u :=
  intervalIntegral.integral_hasDerivAt_right (rho_continuous.intervalIntegrable 0 u)
    rho_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter rho_continuous.continuousAt

noncomputable def identityDifference (u : ℝ) : ℝ := u * rho u - (primitive u - primitive (u - 1))

theorem identityDifference_continuous : Continuous identityDifference :=
  (continuous_id.mul rho_continuous).sub (primitive_continuous.sub
    (primitive_continuous.comp (continuous_id.sub continuous_const)))

theorem identityDifference_hasDerivAt {u : ℝ} (hu : 1 < u) :
    HasDerivAt identityDifference 0 u := by
  have hProd := (hasDerivAt_id u).mul (rho_hasDerivAt hu)
  have hShift := (primitive_hasDerivAt (u - 1)).comp u ((hasDerivAt_id u).sub_const 1)
  have hDiff := hProd.sub ((primitive_hasDerivAt u).sub hShift)
  have hvalue : (1 * rho u + id u * (-rho (u - 1) / u) - (rho u - rho (u - 1) * 1)) = 0 := by
    dsimp only [id_eq]
    field_simp
    ring
  rw [hvalue] at hDiff
  convert! hDiff using 1

theorem identityDifference_one : identityDifference 1 = 0 := by
  have hp1 : primitive 1 = 1 := by
    unfold primitive
    calc
      (∫ t in (0 : ℝ)..1, rho t) = ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact rho_initial ht.2
      _ = 1 := by simp
  have hp0 : primitive 0 = 0 := by simp [primitive]
  simp only [identityDifference, rho_initial (le_refl 1), one_mul, sub_self, hp1, hp0, sub_zero]

theorem rho_unit_integral {u : ℝ} (hu : 1 ≤ u) :
    u * rho u = ∫ t in u - 1..u, rho t := by
  have hzero : identityDifference u = 0 := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
      identityDifference_continuous.continuousOn
      (fun x hx => identityDifference_hasDerivAt hx.1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 1 u)
    simpa only [intervalIntegral.integral_zero, identityDifference_one, sub_zero] using hFTC.symm
  have hInt := intervalIntegral.integral_add_adjacent_intervals
    (rho_continuous.intervalIntegrable (μ := volume) 0 (u - 1)) (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
  change primitive (u - 1) + (∫ t in u - 1..u, rho t) = primitive u at hInt
  unfold identityDifference at hzero
  linarith

theorem rho_antitone_segment (b : ℝ)
    (hprev : ∀ t : ℝ, 0 ≤ t → t ≤ b - 1 → 0 ≤ rho t) : AntitoneOn rho (Set.Icc 1 b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 1 b) rho_continuous.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (rho_hasDerivAt hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(rho_hasDerivAt hx.1).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hprev (x - 1) (by linarith [hx.1])
      (by linarith [hx.2]))) (by linarith [hx.1])

theorem rho_nonneg_upto (n : ℕ) : ∀ u : ℝ, 0 ≤ u → u ≤ (n : ℝ) + 1 → 0 ≤ rho u := by
  induction n with
  | zero =>
      intro u _ hu
      rw [rho_initial (by simpa only [Nat.cast_zero, zero_add] using hu)]
      norm_num
  | succ n ih =>
      intro u hu0 hu
      have hub : u ≤ (n : ℝ) + 2 := by push_cast at hu; linarith
      have hmono : AntitoneOn rho (Set.Icc 1 ((n : ℝ) + 2)) :=
        rho_antitone_segment _ (fun t ht0 htb => ih t ht0 (by linarith))
      by_cases hu1 : u ≤ 1
      · rw [rho_initial hu1]; norm_num
      · have hu1' : 1 < u := lt_of_not_ge hu1
        have hpoint : ∀ t ∈ Set.Icc (u - 1) u, rho u ≤ rho t := by
          intro t ht
          by_cases ht1 : 1 ≤ t
          · exact hmono ⟨ht1, ht.2.trans hub⟩ ⟨hu1'.le, hub⟩ ht.2
          · rw [rho_initial (le_of_not_ge ht1)]
            have h := hmono ⟨le_rfl, by linarith⟩ ⟨hu1'.le, hub⟩ hu1'.le
            simpa only [rho_initial (le_refl 1)] using h
        have hint := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => rho u) volume (u - 1) u)
          (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u) hpoint
        have hconst : (∫ _t in u - 1..u, rho u) = rho u := by simp
        rw [hconst, ← rho_unit_integral hu1'.le] at hint
        have hprod : 0 ≤ (u - 1) * rho u := by nlinarith
        exact nonneg_of_mul_nonneg_right hprod (by linarith)

theorem rho_nonneg (u : ℝ) : 0 ≤ rho u := by
  by_cases hu : u ≤ 1
  · rw [rho_initial hu]; norm_num
  · apply rho_nonneg_upto ⌈u⌉₊ u (by linarith)
    have h := Nat.le_ceil u
    linarith

theorem rho_antitone : Antitone rho := by
  intro x y hxy
  by_cases hy : y ≤ 1
  · rw [rho_initial hy, rho_initial (hxy.trans hy)]
  · have hy1 : 1 < y := lt_of_not_ge hy
    have hmono := rho_antitone_segment y (fun t _ _ => rho_nonneg t)
    by_cases hx : x ≤ 1
    · rw [rho_initial hx]
      have h := hmono ⟨le_rfl, hy1.le⟩ ⟨hy1.le, le_rfl⟩ hy1.le
      simpa only [rho_initial (le_refl 1)] using h
    · exact hmono ⟨le_of_not_ge hx, hxy⟩ ⟨hy1.le, le_rfl⟩ hxy

theorem rho_half_step {u : ℝ} (hu : 1 ≤ u) : rho (u - 1 / 2) ≤ 2 * u * rho u := by
  have hconst := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u - 1 / 2)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => rho (u - 1 / 2)) volume (u - 1) (u - 1 / 2))
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) (u - 1 / 2))
    (fun t ht => rho_antitone ht.2)
  have hvalue : (∫ _t in u - 1..u - 1 / 2, rho (u - 1 / 2)) = (1 / 2 : ℝ) * rho (u - 1 / 2) := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hvalue] at hconst
  have hsub := intervalIntegral.integral_mono_interval (μ := volume)
    (a := u - 1) (b := u - 1 / 2) (c := u - 1) (d := u)
    le_rfl (by linarith) (by linarith)
    (Filter.Eventually.of_forall (fun t => rho_nonneg t))
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
  rw [← rho_unit_integral hu] at hsub
  nlinarith

theorem rho_lower_comparison {u : ℝ} (hu : 2 ≤ u) : rho (u - 1) ≤ 4 * u ^ 2 * rho u := by
  have h1 := rho_half_step (u := u) (by linarith)
  have h2 := rho_half_step (u := u - 1 / 2) (by linarith)
  have harg : u - 1 / 2 - 1 / 2 = u - 1 := by ring
  rw [harg] at h2
  calc
    rho (u - 1) ≤ 2 * (u - 1 / 2) * rho (u - 1 / 2) := h2
    _ ≤ 2 * (u - 1 / 2) * (2 * u * rho u) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (4 * u * (u - 1 / 2)) * rho u := by ring
    _ ≤ 4 * u ^ 2 * rho u := mul_le_mul_of_nonneg_right (by nlinarith) (rho_nonneg u)

theorem rho_pos_initial {u : ℝ} (hu : u ≤ 2) : 0 < rho u := by
  by_cases hu1 : u ≤ 1
  · rw [rho_initial hu1]; norm_num
  · have hu1' : 1 < u := lt_of_not_ge hu1
    rw [rho_first_interval hu1'.le hu]
    have hlog2 : Real.log 2 < 1 := by
      have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two
      simpa only [Real.log_exp] using h
    have hlogu := Real.log_le_log (show 0 < u by linarith) hu
    linarith

theorem rho_pos_upto (n : ℕ) : ∀ u : ℝ, u ≤ (n : ℝ) + 2 → 0 < rho u := by
  induction n with
  | zero => intro u hu; exact rho_pos_initial (by simpa only [Nat.cast_zero, zero_add] using hu)
  | succ n ih =>
      intro u hu
      by_cases hu2 : u ≤ 2
      · exact rho_pos_initial hu2
      · have hu2' : 2 < u := lt_of_not_ge hu2
        have hprev : 0 < rho (u - 1) := ih (u - 1) (by push_cast at hu; linarith)
        have hbound := rho_lower_comparison hu2'.le
        by_contra hnot
        have hnonpos : rho u ≤ 0 := le_of_not_gt hnot
        have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * u ^ 2 by positivity) hnonpos
        linarith

theorem rho_pos (u : ℝ) : 0 < rho u := by
  apply rho_pos_upto ⌈u⌉₊ u
  have h := Nat.le_ceil u
  linarith

theorem rho_upper_comparison {u : ℝ} (hu : 1 ≤ u) : u * rho u ≤ rho (u - 1) := by
  have hInt := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => rho (u - 1)) volume (u - 1) u)
    (fun t ht => rho_antitone ht.1)
  have hconst : (∫ _t in u - 1..u, rho (u - 1)) = rho (u - 1) := by simp
  rw [hconst, ← rho_unit_integral hu] at hInt
  exact hInt

end NumberTheoryLean.Dickman

end

section

namespace NumberTheoryLean.DickmanDecay

open MeasureTheory Filter
open scoped Topology
open Dickman

noncomputable def hazard (u : ℝ) : ℝ := rho (u - 1) / (u * rho u)

theorem hazard_eq_neg_deriv {u : ℝ} (hu : 1 < u) : hazard u = -deriv rho u / rho u := by
  rw [(rho_hasDerivAt hu).deriv]
  unfold hazard
  field_simp

theorem hazard_ge_one {u : ℝ} (hu : 2 ≤ u) : 1 ≤ hazard u := by
  unfold hazard
  apply (le_div_iff₀ (mul_pos (show 0 < u by linarith) (rho_pos u))).mpr
  simpa only [one_mul] using rho_upper_comparison (u := u) (by linarith)

theorem deriv_le_of_hazard {u rate : ℝ} (hu : 1 < u) (hrate : rate ≤ hazard u) :
    deriv rho u ≤ -rate * rho u := by
  rw [hazard_eq_neg_deriv hu] at hrate
  have h := (le_div_iff₀ (rho_pos u)).mp hrate
  linarith

theorem rho_exponential_comparison (T rate a b : ℝ) (hT : 2 ≤ T)
    (htail : ∀ t : ℝ, T ≤ t → rate ≤ hazard t) (ha : T ≤ a) (hab : a ≤ b) :
    rho b ≤ rho a * Real.exp (-rate * (b - a)) := by
  let H : ℝ → ℝ := fun t => Real.exp (rate * t) * rho t
  have hCont : Continuous H :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul rho_continuous
  have hDeriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt H (Real.exp (rate * t) * (deriv rho t + rate * rho t)) t := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have hExp := ((hasDerivAt_id t).const_mul rate).exp
    have hRho := (rho_hasDerivAt ht1).differentiableAt.hasDerivAt
    have hProd := hExp.mul hRho
    convert! hProd using 1
    simp only [id_eq, mul_one]
    ring
  have hMono : AntitoneOn H (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hCont.continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (hDeriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hDeriv t ht).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hd := deriv_le_of_hazard (u := t) (rate := rate) (by linarith [ht.1]) (htail t (by linarith [ht.1]))
      linarith
  have hHb : H b ≤ H a := hMono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hQ : rho b ≤ Real.exp (rate * a) * rho a / Real.exp (rate * b) := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    dsimp [H] at hHb
    nlinarith
  calc
    rho b ≤ Real.exp (rate * a) * rho a / Real.exp (rate * b) := hQ
    _ = rho a * (Real.exp (rate * a) / Real.exp (rate * b)) := by ring
    _ = rho a * Real.exp (-rate * (b - a)) := by rw [← Real.exp_sub]; congr 1; congr 1; ring

theorem unit_exponential_integral (rate u : ℝ) (hrate : rate ≠ 0) :
    (∫ t in u - 1..u, Real.exp (-rate * (t - (u - 1)))) = (1 - Real.exp (-rate)) / rate := by
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => Real.exp (-rate * t)) (u - 1)]
  simp only [sub_self, sub_sub_cancel]
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hrate), integral_exp]
  simp only [mul_zero, mul_one, Real.exp_zero, smul_eq_mul]
  field_simp
  ring

theorem hazard_bootstrap (T rate u : ℝ) (hT : 2 ≤ T) (hrate : 0 < rate)
    (htail : ∀ t : ℝ, T ≤ t → rate ≤ hazard t) (hu : T + 1 ≤ u) :
    rate / (1 - Real.exp (-rate)) ≤ hazard u := by
  have hu1 : 1 ≤ u := by linarith
  have hcomp : ∀ t ∈ Set.Icc (u - 1) u,
      rho t ≤ rho (u - 1) * Real.exp (-rate * (t - (u - 1))) := by
    intro t ht
    exact rho_exponential_comparison T rate (u - 1) t hT htail (by linarith) ht.1
  have hCont : Continuous (fun t : ℝ => rho (u - 1) * Real.exp (-rate * (t - (u - 1)))) := by fun_prop
  have hInt := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
    (hCont.intervalIntegrable (μ := volume) (u - 1) u) hcomp
  rw [← rho_unit_integral hu1, intervalIntegral.integral_const_mul,
    unit_exponential_integral rate u (ne_of_gt hrate)] at hInt
  have he : 0 < 1 - Real.exp (-rate) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold hazard
  apply (div_le_div_iff₀ he (mul_pos (show 0 < u by linarith) (rho_pos u))).mpr
  rw [← mul_div_assoc] at hInt
  have hmul := (le_div_iff₀ hrate).mp hInt
  nlinarith

theorem bootstrap_uniform_gain (L rate : ℝ) (hrate1 : 1 ≤ rate) (hrateL : rate ≤ L) :
    rate + Real.exp (-L) ≤ rate / (1 - Real.exp (-rate)) := by
  have hrate0 : 0 < rate := by linarith
  have he0 : 0 < Real.exp (-rate) := Real.exp_pos _
  have hd0 : 0 < Real.exp (-L) := Real.exp_pos _
  have hle : Real.exp (-L) ≤ Real.exp (-rate) := Real.exp_le_exp.mpr (by linarith)
  have hden : 0 < 1 - Real.exp (-rate) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  apply (le_div_iff₀ hden).mpr
  nlinarith [mul_nonneg (show 0 ≤ rate - 1 by linarith) he0.le, mul_nonneg hd0.le he0.le]

theorem hazard_step_bound (L : ℝ) (hL : 1 ≤ L) (n : ℕ) :
    ∀ u : ℝ, (n : ℝ) + 2 ≤ u →
      min L (1 + (n : ℝ) * Real.exp (-L)) ≤ hazard u := by
  induction n with
  | zero =>
      intro u hu
      simp only [Nat.cast_zero, zero_mul, add_zero, min_eq_right hL]
      exact hazard_ge_one (by simpa only [Nat.cast_zero, zero_add] using hu)
  | succ n ih =>
      intro u hu
      let d := Real.exp (-L)
      let rate := min L (1 + (n : ℝ) * d)
      have hd : 0 < d := Real.exp_pos _
      have hr1 : 1 ≤ rate := le_min hL (by have hn := Nat.cast_nonneg (α := ℝ) n; nlinarith)
      have hrL : rate ≤ L := min_le_left _ _
      have htail : ∀ t : ℝ, (n : ℝ) + 2 ≤ t → rate ≤ hazard t := fun t ht => ih t ht
      have hboost := hazard_bootstrap ((n : ℝ) + 2) rate u
        (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith) (by linarith) htail
        (by push_cast at hu; linarith)
      have hgain := bootstrap_uniform_gain L rate hr1 hrL
      have hstep : min L (1 + ((n + 1 : ℕ) : ℝ) * d) ≤ rate + d := by
        by_cases hcase : L ≤ 1 + (n : ℝ) * d
        · have hr : rate = L := min_eq_left hcase
          rw [hr]
          exact (min_le_left _ _).trans (by linarith)
        · have hr : rate = 1 + (n : ℝ) * d := min_eq_right (le_of_not_ge hcase)
          rw [hr]
          have hm := min_le_right L (1 + ((n + 1 : ℕ) : ℝ) * d)
          push_cast at hm ⊢
          linarith
      exact hstep.trans (hgain.trans hboost)

theorem exists_hazard_tail (rate : ℝ) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ u : ℝ, T ≤ u → rate ≤ hazard u := by
  let L := max 1 rate
  let d := Real.exp (-L)
  have hL : 1 ≤ L := le_max_left _ _
  have hd : 0 < d := Real.exp_pos _
  obtain ⟨n, hn⟩ := exists_nat_ge ((L - 1) / d)
  have hreach : L ≤ 1 + (n : ℝ) * d := by
    have h := (div_le_iff₀ hd).mp hn
    linarith
  refine ⟨(n : ℝ) + 2, by have h := Nat.cast_nonneg (α := ℝ) n; linarith, ?_⟩
  intro u hu
  have h := hazard_step_bound L hL n u hu
  rw [min_eq_left hreach] at h
  exact (le_max_right 1 rate).trans h

theorem rho_exponential_majorant (rate : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℝ, 2 ≤ T ∧ ∀ u : ℝ, T ≤ u →
      rho u ≤ C * Real.exp (-rate * u) := by
  obtain ⟨T, hT, htail⟩ := exists_hazard_tail rate
  refine ⟨rho T * Real.exp (rate * T), mul_pos (rho_pos T) (Real.exp_pos _), T, hT, ?_⟩
  intro u hu
  have h := rho_exponential_comparison T rate T u hT htail le_rfl hu
  have heq : Real.exp (-rate * (u - T)) = Real.exp (rate * T) * Real.exp (-rate * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq] at h
  simpa only [mul_assoc] using h

theorem rho_faster_than_exponential (rate : ℝ) :
    Tendsto (fun u : ℝ => Real.exp (rate * u) * rho u) atTop (𝓝 0) := by
  obtain ⟨C, hC, T, _, hbound⟩ := rho_exponential_majorant (rate + 1)
  have hUpper : (fun u : ℝ => Real.exp (rate * u) * rho u) ≤ᶠ[atTop]
      (fun u => C * Real.exp (-u)) := by
    apply eventually_atTop.mpr
    refine ⟨T, ?_⟩
    intro u hu
    have h := mul_le_mul_of_nonneg_left (hbound u hu) (Real.exp_pos (rate * u)).le
    have heq : Real.exp (rate * u) * (C * Real.exp (-(rate + 1) * u)) = C * Real.exp (-u) := by
      calc
        _ = C * (Real.exp (rate * u) * Real.exp (-(rate + 1) * u)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 1; congr 1; ring
    rw [heq] at h
    exact h
  have hLower : (0 : ℝ → ℝ) ≤ᶠ[atTop] (fun u : ℝ => Real.exp (rate * u) * rho u) :=
    Filter.Eventually.of_forall (fun u => mul_nonneg (Real.exp_pos _).le (rho_nonneg u))
  have hLimit : Tendsto (fun u : ℝ => C * Real.exp (-u)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  exact squeeze_zero' hLower hUpper hLimit

theorem rho_tendsto_zero : Tendsto rho atTop (𝓝 0) := by
  simpa only [zero_mul, Real.exp_zero, one_mul] using rho_faster_than_exponential 0

end NumberTheoryLean.DickmanDecay

end

end Erdos970

end OAI

namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.LinearSieveFunctions

open MeasureTheory Filter
open scoped Topology

noncomputable def plus : ℝ → ℝ := DelayConstruction.delay 1

theorem plus_continuous : Continuous plus := DelayConstruction.delay_continuous 1

theorem plus_initial {u : ℝ} (hu : u ≤ 1) : plus u = 1 := DelayConstruction.delay_initial 1 hu

noncomputable def f (A s : ℝ) : ℝ :=
  if s ≤ 2 then 0 else A * (plus (s - 1) - Dickman.rho (s - 1)) / (2 * s)

noncomputable def F (A s : ℝ) : ℝ :=
  A * (plus (s - 1) + Dickman.rho (s - 1)) / (2 * s)

theorem f_initial (A : ℝ) {s : ℝ} (hs : s ≤ 2) : f A s = 0 := by simp only [f, if_pos hs]

theorem f_eq_difference (A s : ℝ) :
    f A s = A * (plus (s - 1) - Dickman.rho (s - 1)) / (2 * s) := by
  by_cases hs : s ≤ 2
  · rw [f_initial A hs, plus_initial (by linarith), Dickman.rho_initial (by linarith)]
    simp
  · simp only [f, if_neg hs]

theorem plus_add_rho_initial {u : ℝ} (hu : u ≤ 2) : plus u + Dickman.rho u = 2 := by
  change DelayConstruction.delay 1 u + DelayConstruction.delay (-1) u = 2
  rw [DelayConstruction.delay_eq_stepApprox 1 1 (by norm_num; exact hu),
    DelayConstruction.delay_eq_stepApprox (-1) 1 (by norm_num; exact hu)]
  simp only [DelayConstruction.stepApprox, DelayConstruction.kernel, one_mul, neg_one_mul]
  ring

theorem mass_f (A : ℝ) {s : ℝ} (hs : s ≠ 0) :
    s * f A s = (A / 2) * (plus (s - 1) - Dickman.rho (s - 1)) := by
  rw [f_eq_difference]
  field_simp

theorem mass_F (A : ℝ) {s : ℝ} (hs : s ≠ 0) :
    s * F A s = (A / 2) * (plus (s - 1) + Dickman.rho (s - 1)) := by
  unfold F
  field_simp

theorem F_initial (A : ℝ) {s : ℝ} (hs0 : 0 < s) (hs3 : s ≤ 3) : F A s = A / s := by
  unfold F
  rw [plus_add_rho_initial (by linarith)]
  field_simp

theorem f_continuousAt_of_ne_zero (A : ℝ) {s : ℝ} (hs : s ≠ 0) : ContinuousAt (f A) s := by
  have hnum : Continuous (fun x : ℝ => A * (plus (x - 1) - Dickman.rho (x - 1))) :=
    continuous_const.mul ((plus_continuous.comp (continuous_id.sub continuous_const)).sub
      (Dickman.rho_continuous.comp (continuous_id.sub continuous_const)))
  have hraw : ContinuousAt (fun x : ℝ => A * (plus (x - 1) - Dickman.rho (x - 1)) / (2 * x)) s :=
    hnum.continuousAt.div (continuous_const.mul continuous_id).continuousAt (by exact mul_ne_zero (by norm_num) hs)
  exact (continuousAt_congr (Filter.Eventually.of_forall (f_eq_difference A))).mpr hraw

theorem f_continuous (A : ℝ) : Continuous (f A) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : s = 0
  · subst s
    have heq : f A =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 2)] with x hx
      exact f_initial A hx.le
    exact (continuousAt_congr heq).mpr continuous_const.continuousAt
  · exact f_continuousAt_of_ne_zero A hs

theorem F_continuousAt (A : ℝ) {s : ℝ} (hs : s ≠ 0) : ContinuousAt (F A) s := by
  have hnum : Continuous (fun x : ℝ => A * (plus (x - 1) + Dickman.rho (x - 1))) :=
    continuous_const.mul ((plus_continuous.comp (continuous_id.sub continuous_const)).add
      (Dickman.rho_continuous.comp (continuous_id.sub continuous_const)))
  exact hnum.continuousAt.div (continuous_const.mul continuous_id).continuousAt (mul_ne_zero (by norm_num) hs)

theorem gap_identity (A : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    F A s - f A s = A * Dickman.rho (s - 1) / s := by
  rw [f_eq_difference]
  unfold F
  have hs0 : s ≠ 0 := by linarith
  field_simp
  ring

theorem mass_f_hasDerivAt (A : ℝ) {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x => x * f A x) (F A (s - 1)) s := by
  have hp : HasDerivAt plus (plus (s - 1 - 1) / (s - 1)) (s - 1) := by
    simpa only [plus, one_mul] using DelayConstruction.delay_hasDerivAt 1 (u := s - 1) (by linarith)
  have hpShift := hp.comp s ((hasDerivAt_id s).sub_const 1)
  have hrShift := (Dickman.rho_hasDerivAt (u := s - 1) (by linarith)).comp s ((hasDerivAt_id s).sub_const 1)
  have hraw := (hpShift.sub hrShift).const_mul (A / 2)
  have heq : (fun x => x * f A x) =ᶠ[𝓝 s]
      (fun x => (A / 2) * (plus (x - 1) - Dickman.rho (x - 1))) := by
    filter_upwards [Ioi_mem_nhds (show 0 < s by linarith)] with x hx
    exact mass_f A (ne_of_gt hx)
  have hd := hraw.congr_of_eventuallyEq heq
  convert! hd using 1
  unfold F
  field_simp
  ring

theorem mass_F_hasDerivAt (A : ℝ) {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x => x * F A x) (f A (s - 1)) s := by
  have hp : HasDerivAt plus (plus (s - 1 - 1) / (s - 1)) (s - 1) := by
    simpa only [plus, one_mul] using DelayConstruction.delay_hasDerivAt 1 (u := s - 1) (by linarith)
  have hpShift := hp.comp s ((hasDerivAt_id s).sub_const 1)
  have hrShift := (Dickman.rho_hasDerivAt (u := s - 1) (by linarith)).comp s ((hasDerivAt_id s).sub_const 1)
  have hraw := (hpShift.add hrShift).const_mul (A / 2)
  have heq : (fun x => x * F A x) =ᶠ[𝓝 s]
      (fun x => (A / 2) * (plus (x - 1) + Dickman.rho (x - 1))) := by
    filter_upwards [Ioi_mem_nhds (show 0 < s by linarith)] with x hx
    exact mass_F A (ne_of_gt hx)
  have hd := hraw.congr_of_eventuallyEq heq
  convert! hd using 1
  rw [f_eq_difference]
  field_simp
  ring

theorem F_continuousOn (A : ℝ) : ContinuousOn (F A) (Set.Ioi 0) := by
  intro s hs
  exact (F_continuousAt A (ne_of_gt hs)).continuousWithinAt

theorem mass_f_integral (A : ℝ) {s : ℝ} (hs : 2 ≤ s) :
    s * f A s = ∫ t in (2 : ℝ)..s, F A (t - 1) := by
  have hInt : IntervalIntegrable (fun t : ℝ => F A (t - 1)) volume 2 s := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hs] at ht
    have hF := F_continuousAt A (s := t - 1) (by linarith [ht.1])
    have hshift : ContinuousAt (fun x : ℝ => x - 1) t := (continuous_id.sub continuous_const).continuousAt
    exact (hF.comp (f := fun x : ℝ => x - 1) (x := t) hshift).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    (continuous_id.mul (f_continuous A)).continuousOn
    (fun t ht => mass_f_hasDerivAt A ht.1) hInt
  simpa only [Pi.mul_apply, id_eq, f_initial A (le_refl 2), mul_zero, sub_zero] using hFTC.symm

theorem f_first_formula (A : ℝ) {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    f A s = A * Real.log (s - 1) / s := by
  have hMass := mass_f_integral A hs2
  have hInt : (∫ t in (2 : ℝ)..s, F A (t - 1)) = A * Real.log (s - 1) := by
    calc
      (∫ t in (2 : ℝ)..s, F A (t - 1)) = ∫ t in (2 : ℝ)..s, A / (t - 1) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hs2] at ht
        change F A (t - 1) = A / (t - 1)
        exact F_initial A (by linarith [ht.1]) (by linarith [ht.2])
      _ = ∫ t in (1 : ℝ)..s - 1, A / t := by
        simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
          intervalIntegral.integral_comp_sub_right (fun t : ℝ => A / t) 1 (a := 2) (b := s)
      _ = A * ∫ t in (1 : ℝ)..s - 1, 1 / t := by
        simp only [div_eq_mul_inv, one_mul, intervalIntegral.integral_const_mul]
      _ = _ := by rw [integral_one_div_of_pos (by norm_num) (by linarith), div_one]
  rw [hInt] at hMass
  apply (eq_div_iff (show s ≠ 0 by linarith)).mpr
  nlinarith

theorem gap_pos {A s : ℝ} (hA : 0 < A) (hs : 1 ≤ s) : 0 < F A s - f A s := by
  rw [gap_identity A hs]
  exact div_pos (mul_pos hA (Dickman.rho_pos _)) (by linarith)

end NumberTheoryLean.LinearSieveFunctions

end

end Erdos970

end OAI

namespace OAI

namespace Erdos970

section

open scoped Interval
open MeasureTheory
open Filter

namespace ErdosAverageCertificates

noncomputable section

noncomputable def buchstabStage : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, u =>
      if u ≤ 2 then 1
      else 1 + ∫ t in 1..u - 1, buchstabStage n t / t

@[simp] theorem buchstabStage_zero (u : ℝ) : buchstabStage 0 u = 1 := rfl

theorem buchstabStage_succ_eq_integral {n : ℕ} {u : ℝ} (hu : 2 < u) :
    buchstabStage (n + 1) u =
      1 + ∫ t in 1..u - 1, buchstabStage n t / t := by
  rw [buchstabStage, if_neg (not_le_of_gt hu)]

theorem buchstabStage_succ_eq_stage {n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hun : u ≤ n + 2) :
    buchstabStage (n + 1) u = buchstabStage n u := by
  induction n generalizing u with
  | zero =>
      have hu2 : u ≤ 2 := by simpa using hun
      simp [buchstabStage, hu2]
  | succ n ih =>
      by_cases hu2 : u ≤ 2
      · simp [buchstabStage, hu2]
      · have hu2' : 2 < u := lt_of_not_ge hu2
        rw [buchstabStage_succ_eq_integral hu2',
          buchstabStage_succ_eq_integral hu2']
        congr 1
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
          simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
        have htupper : t ≤ n + 2 := by
          norm_num at hun ⊢
          linarith [ht'.2]
        change buchstabStage (n + 1) t / t = buchstabStage n t / t
        rw [ih ht'.1 htupper]

theorem buchstabStage_eq_of_le {m n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hum : u ≤ m + 2) (hmn : m ≤ n) :
    buchstabStage n u = buchstabStage m u := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      have hun : u ≤ n + 2 := by
        exact hum.trans (by exact_mod_cast Nat.add_le_add_right hmn 2)
      rw [buchstabStage_succ_eq_stage hu1 hun, ih]

noncomputable def buchstabAux (u : ℝ) : ℝ :=
  if u < 1 then 0 else buchstabStage ⌈u⌉₊ u

noncomputable def buchstabFunction (u : ℝ) : ℝ :=
  if u < 1 then 0 else buchstabAux u / u

theorem buchstabAux_eq_stage {n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hun : u ≤ n + 2) :
    buchstabAux u = buchstabStage n u := by
  rw [buchstabAux, if_neg (not_lt_of_ge hu1)]
  let k : ℕ := max ⌈u⌉₊ n
  have huceil : u ≤ (⌈u⌉₊ : ℝ) + 2 :=
    (Nat.le_ceil u).trans (by norm_num)
  have hceilk : ⌈u⌉₊ ≤ k := le_max_left _ _
  have hnk : n ≤ k := le_max_right _ _
  calc
    buchstabStage ⌈u⌉₊ u = buchstabStage k u :=
      (buchstabStage_eq_of_le hu1 huceil hceilk).symm
    _ = buchstabStage n u := buchstabStage_eq_of_le hu1 hun hnk

theorem buchstabFunction_eq_aux_div {u : ℝ} (hu : 1 ≤ u) :
    buchstabFunction u = buchstabAux u / u := by
  rw [buchstabFunction, if_neg (not_lt_of_ge hu)]

theorem buchstabAux_eq_one {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    buchstabAux u = 1 := by
  simpa using buchstabAux_eq_stage (n := 0) hu1 (by simpa using hu2)

theorem buchstabFunction_eq_inv {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    buchstabFunction u = u⁻¹ := by
  rw [buchstabFunction_eq_aux_div hu1, buchstabAux_eq_one hu1 hu2]
  exact one_div u

theorem mul_buchstabFunction {u : ℝ} (hu : 1 ≤ u) :
    u * buchstabFunction u = buchstabAux u := by
  rw [buchstabFunction_eq_aux_div hu]
  field_simp [show u ≠ 0 by linarith]

theorem buchstabAux_eq_one_add_integral {u : ℝ} (hu : 2 < u) :
    buchstabAux u = 1 + ∫ t in 1..u - 1, buchstabFunction t := by
  let n : ℕ := ⌈u⌉₊
  have hu1 : 1 ≤ u := by linarith
  have hun : u ≤ ((n + 1 : ℕ) : ℝ) + 2 := by
    dsimp [n]
    have hceil := Nat.le_ceil u
    norm_num at hceil ⊢
    linarith
  rw [buchstabAux_eq_stage hu1 hun,
    buchstabStage_succ_eq_integral hu]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  have htn : t ≤ (n : ℝ) + 2 := by
    dsimp [n]
    have hceil := Nat.le_ceil u
    linarith [ht'.2]
  change buchstabStage n t / t = buchstabFunction t
  rw [← buchstabAux_eq_stage ht'.1 htn,
    ← buchstabFunction_eq_aux_div ht'.1]

private noncomputable def buchstabStageIntegrand (n : ℕ) (t : ℝ) : ℝ :=
  buchstabStage n (max t 1) / max t 1

private theorem integral_buchstabStageIntegrand_eq {n : ℕ} {u : ℝ}
    (hu : 2 ≤ u) :
    (∫ t in 1..u - 1, buchstabStageIntegrand n t) =
      ∫ t in 1..u - 1, buchstabStage n t / t := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  simp [buchstabStageIntegrand, max_eq_left ht'.1]

private theorem continuous_buchstabStage : ∀ n : ℕ,
    Continuous (buchstabStage n)
  | 0 => by exact continuous_const
  | n + 1 => by
      have hstage := continuous_buchstabStage n
      have hmax : Continuous (fun t : ℝ ↦ max t 1) :=
        continuous_id.max continuous_const
      have hmax0 : ∀ t : ℝ, max t 1 ≠ 0 := fun t ↦ by
        have : (1 : ℝ) ≤ max t 1 := le_max_right _ _
        linarith
      have hint : Continuous (buchstabStageIntegrand n) := by
        unfold buchstabStageIntegrand
        exact (hstage.comp hmax).div hmax (hmax0)
      have hright : Continuous (fun u : ℝ ↦
          1 + ∫ t in 1..u - 1, buchstabStageIntegrand n t) := by
        have hprimitive : Continuous (fun v : ℝ ↦
            ∫ t in 1..v, buchstabStageIntegrand n t) :=
          (intervalIntegral.differentiable_integral_of_continuous hint).continuous
        exact continuous_const.add
          (hprimitive.comp (continuous_id.sub continuous_const))
      rw [show buchstabStage (n + 1) = fun u : ℝ ↦
          if u ≤ 2 then 1
          else 1 + ∫ t in 1..u - 1, buchstabStageIntegrand n t by
        funext u
        by_cases hu : u ≤ 2
        · simp [buchstabStage, hu]
        · rw [buchstabStage, if_neg hu,
            integral_buchstabStageIntegrand_eq (le_of_not_ge hu)]
          simp [hu] ]
      apply continuous_if_le continuous_id continuous_const
      · exact continuous_const.continuousOn
      · exact hright.continuousOn
      · rintro u rfl
        norm_num

theorem continuousOn_buchstabAux : ContinuousOn buchstabAux (Set.Ici 1) := by
  intro u hu
  let n : ℕ := ⌈u⌉₊
  have huBound : u < (n : ℝ) + 2 := by
    dsimp [n]
    have hceil := Nat.le_ceil u
    linarith
  have hlocal : ∀ᶠ v in nhdsWithin u (Set.Ici (1 : ℝ)),
      buchstabAux v = buchstabStage n v := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds huBound),
      eventually_mem_nhdsWithin] with v hvBound hv1
    exact buchstabAux_eq_stage hv1 hvBound.le
  exact (continuous_buchstabStage n).continuousAt.continuousWithinAt.congr_of_eventuallyEq
    hlocal (buchstabAux_eq_stage hu huBound.le)

theorem continuousOn_buchstabFunction :
    ContinuousOn buchstabFunction (Set.Ici 1) := by
  have hdiv : ContinuousOn (fun u ↦ buchstabAux u / u) (Set.Ici (1 : ℝ)) :=
    continuousOn_buchstabAux.div continuousOn_id fun u hu ↦ by
      change 1 ≤ u at hu
      linarith
  exact hdiv.congr fun u hu ↦ buchstabFunction_eq_aux_div hu

private noncomputable def buchstabContinuousExtension (t : ℝ) : ℝ :=
  buchstabFunction (max t 1)

private theorem continuous_buchstabContinuousExtension :
    Continuous buchstabContinuousExtension := by
  have hmax : Continuous (fun t : ℝ ↦ max t 1) :=
    continuous_id.max continuous_const
  unfold buchstabContinuousExtension
  simpa only [Function.comp_def] using
    continuousOn_buchstabFunction.comp_continuous hmax
      (fun t ↦ le_max_right t 1)

private theorem integral_buchstabContinuousExtension_eq {u : ℝ} (hu : 2 ≤ u) :
    (∫ t in 1..u - 1, buchstabContinuousExtension t) =
      ∫ t in 1..u - 1, buchstabFunction t := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  simp [buchstabContinuousExtension, max_eq_left ht'.1]

theorem hasDerivAt_buchstabAux {u : ℝ} (hu : 2 < u) :
    HasDerivAt buchstabAux (buchstabFunction (u - 1)) u := by
  have hext := continuous_buchstabContinuousExtension
  have hprim := intervalIntegral.integral_hasDerivAt_right
    (a := (1 : ℝ)) (b := u - 1)
    (hext.intervalIntegrable _ _)
    hext.aestronglyMeasurable.stronglyMeasurableAtFilter hext.continuousAt
  have hcomp := hprim.comp u ((hasDerivAt_id u).sub_const 1)
  have hright : HasDerivAt
      (fun v : ℝ ↦ 1 + ∫ t in 1..v - 1, buchstabContinuousExtension t)
      (buchstabContinuousExtension (u - 1)) u := by
    have h := hcomp.const_add 1
    change HasDerivAt
      (fun v : ℝ ↦ 1 + ∫ t in 1..v - 1, buchstabContinuousExtension t)
      (buchstabContinuousExtension (u - 1) * 1) u at h
    simpa only [mul_one] using h
  have heq : buchstabAux =ᶠ[nhds u]
      fun v : ℝ ↦ 1 + ∫ t in 1..v - 1, buchstabContinuousExtension t := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [buchstabAux_eq_one_add_integral hv,
      integral_buchstabContinuousExtension_eq hv.le]
  have h := hright.congr_of_eventuallyEq heq
  simpa [buchstabContinuousExtension, max_eq_left (by linarith : (1 : ℝ) ≤ u - 1)] using h

theorem hasDerivAt_mul_buchstabFunction {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun v ↦ v * buchstabFunction v)
      (buchstabFunction (u - 1)) u := by
  have heq : (fun v : ℝ ↦ v * buchstabFunction v) =ᶠ[nhds u] buchstabAux := by
    filter_upwards [Ioi_mem_nhds (show 1 < u by linarith)] with v hv
    exact mul_buchstabFunction hv.le
  exact (hasDerivAt_buchstabAux hu).congr_of_eventuallyEq heq

theorem hasDerivAt_buchstabFunction {u : ℝ} (hu : 2 < u) :
    HasDerivAt buchstabFunction
      ((buchstabFunction (u - 1) - buchstabFunction u) / u) u := by
  have hu0 : u ≠ 0 := by linarith
  have hquot := (hasDerivAt_buchstabAux hu).div (hasDerivAt_id u) hu0
  have hEq : ∀ᶠ v in nhds u, buchstabFunction v = buchstabAux v / v := by
    filter_upwards [Ioi_mem_nhds (show 1 < u by linarith)] with v hv
    exact buchstabFunction_eq_aux_div hv.le
  have h := hquot.congr_of_eventuallyEq hEq
  apply h.congr_deriv
  dsimp only [id_eq, one_mul]
  rw [← mul_buchstabFunction (show 1 ≤ u by linarith)]
  field_simp

private theorem buchstabStage_nonneg : ∀ n : ℕ, ∀ {u : ℝ}, 1 ≤ u →
    0 ≤ buchstabStage n u
  | 0, _, _ => by simp [buchstabStage]
  | n + 1, u, hu => by
      by_cases hu2 : u ≤ 2
      · simp [buchstabStage, hu2]
      · rw [buchstabStage_succ_eq_integral (lt_of_not_ge hu2)]
        have hInt : 0 ≤ ∫ t in 1..u - 1, buchstabStage n t / t := by
          apply intervalIntegral.integral_nonneg (by linarith)
          intro t ht
          have ht1 : 1 ≤ t := by linarith [ht.1]
          exact div_nonneg (buchstabStage_nonneg n ht1) (by linarith)
        linarith

private theorem buchstabStage_one_le : ∀ n : ℕ, ∀ {u : ℝ}, 1 ≤ u →
    1 ≤ buchstabStage n u
  | 0, _, _ => by simp [buchstabStage]
  | n + 1, u, hu => by
      by_cases hu2 : u ≤ 2
      · simp [buchstabStage, hu2]
      · rw [buchstabStage_succ_eq_integral (lt_of_not_ge hu2)]
        have hInt : 0 ≤ ∫ t in 1..u - 1, buchstabStage n t / t := by
          apply intervalIntegral.integral_nonneg (by linarith)
          intro t ht
          have ht1 : 1 ≤ t := by linarith [ht.1]
          exact div_nonneg (buchstabStage_nonneg n ht1) (by linarith)
        linarith

theorem buchstabAux_one_le {u : ℝ} (hu : 1 ≤ u) :
    1 ≤ buchstabAux u := by
  rw [buchstabAux_eq_stage (n := ⌈u⌉₊) hu
    ((Nat.le_ceil u).trans (by norm_num))]
  exact buchstabStage_one_le _ hu

theorem buchstabFunction_nonneg {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ buchstabFunction u := by
  rw [buchstabFunction_eq_aux_div hu]
  exact div_nonneg (buchstabAux_one_le hu |>.trans' zero_le_one) (by linarith)

private theorem buchstabFunction_le_one_induction : ∀ n : ℕ,
    ∀ {u : ℝ}, 1 ≤ u → u ≤ n + 2 → buchstabFunction u ≤ 1
  | 0, u, hu1, hu2 => by
      rw [buchstabFunction_eq_inv hu1 (by simpa using hu2)]
      exact inv_le_one_of_one_le₀ hu1
  | n + 1, u, hu1, huN => by
      by_cases hu2 : u ≤ 2
      · rw [buchstabFunction_eq_inv hu1 hu2]
        exact inv_le_one_of_one_le₀ hu1
      · have hu2' : 2 < u := lt_of_not_ge hu2
        rw [buchstabFunction_eq_aux_div hu1,
          buchstabAux_eq_one_add_integral hu2']
        rw [div_le_iff₀ (by linarith : 0 < u)]
        have hInt : (∫ t in 1..u - 1, buchstabFunction t) ≤ u - 2 := by
          have hcont : ContinuousOn buchstabFunction (Set.Icc (1 : ℝ) (u - 1)) :=
            continuousOn_buchstabFunction.mono (by
              intro t ht
              exact ht.1)
          calc
            (∫ t in 1..u - 1, buchstabFunction t) ≤
                ∫ _t in 1..u - 1, (1 : ℝ) := by
              apply intervalIntegral.integral_mono_on (by linarith)
              · exact ContinuousOn.intervalIntegrable (by
                  rwa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)])
              · exact continuousOn_const.intervalIntegrable
              · intro t ht
                have ht1 : 1 ≤ t := ht.1
                have htu : t ≤ n + 2 := by
                  norm_num at huN ⊢
                  linarith [ht.2]
                exact buchstabFunction_le_one_induction n ht1 htu
            _ = u - 2 := by simp; ring
        linarith

theorem buchstabFunction_le_one {u : ℝ} (hu : 1 ≤ u) :
    buchstabFunction u ≤ 1 := by
  let n : ℕ := ⌈u⌉₊
  apply buchstabFunction_le_one_induction n hu
  dsimp [n]
  exact (Nat.le_ceil u).trans (by norm_num)

theorem abs_buchstabFunction_le_one {u : ℝ} (hu : 1 ≤ u) :
    |buchstabFunction u| ≤ 1 := by
  rw [abs_of_nonneg (buchstabFunction_nonneg hu)]
  exact buchstabFunction_le_one hu

theorem abs_deriv_buchstabFunction_le_two_div {u : ℝ} (hu : 2 < u) :
    |deriv buchstabFunction u| ≤ 2 / u := by
  rw [(hasDerivAt_buchstabFunction hu).deriv, abs_div,
    abs_of_pos (by linarith : 0 < u)]
  have hnum : |buchstabFunction (u - 1) - buchstabFunction u| ≤ 2 := by
    calc
      |buchstabFunction (u - 1) - buchstabFunction u| ≤
          |buchstabFunction (u - 1)| + |buchstabFunction u| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add
        (abs_buchstabFunction_le_one (by linarith))
        (abs_buchstabFunction_le_one (by linarith))
      _ = 2 := by norm_num
  exact div_le_div_of_nonneg_right hnum (by linarith)

theorem abs_buchstabFunction_sub_shift_le_two_div {u : ℝ} (hu : 3 < u) :
    |buchstabFunction u - buchstabFunction (u - 1)| ≤ 2 / (u - 1) := by
  have hdiff : ∀ x ∈ Set.Icc (u - 1) u,
      DifferentiableAt ℝ buchstabFunction x := by
    intro x hx
    exact (hasDerivAt_buchstabFunction (by linarith [hx.1])).differentiableAt
  have hbound : ∀ x ∈ Set.Icc (u - 1) u,
      ‖deriv buchstabFunction x‖ ≤ 2 / (u - 1) := by
    intro x hx
    rw [Real.norm_eq_abs]
    calc
      |deriv buchstabFunction x| ≤ 2 / x :=
        abs_deriv_buchstabFunction_le_two_div (by linarith [hx.1])
      _ ≤ 2 / (u - 1) := by
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hx.1
  have hmv := (convex_Icc (u - 1) u).norm_image_sub_le_of_norm_deriv_le
    hdiff hbound (Set.left_mem_Icc.mpr (by linarith))
      (Set.right_mem_Icc.mpr (by linarith))
  simpa only [show u - (u - 1) = 1 by ring, norm_one, mul_one, Real.norm_eq_abs] using hmv

theorem abs_deriv_buchstabFunction_le_two_div_mul_sub_one {u : ℝ}
    (hu : 3 < u) :
    |deriv buchstabFunction u| ≤ 2 / (u * (u - 1)) := by
  rw [(hasDerivAt_buchstabFunction (by linarith)).deriv, abs_div,
    abs_of_pos (by linarith : 0 < u)]
  have h := abs_buchstabFunction_sub_shift_le_two_div hu
  rw [abs_sub_comm] at h
  calc
    |buchstabFunction (u - 1) - buchstabFunction u| / u ≤
        (2 / (u - 1)) / u :=
      div_le_div_of_nonneg_right h (by linarith)
    _ = 2 / (u * (u - 1)) := by
      field_simp [show u ≠ 0 by linarith, show u - 1 ≠ 0 by linarith]

theorem continuousOn_deriv_buchstabFunction :
    ContinuousOn (deriv buchstabFunction) (Set.Ioi 2) := by
  have hω : ContinuousOn buchstabFunction (Set.Ioi (2 : ℝ)) :=
    continuousOn_buchstabFunction.mono (Set.Ioi_subset_Ici_self.trans
      (Set.Ici_subset_Ici.mpr (by norm_num)))
  have hshift : ContinuousOn (fun u : ℝ ↦ buchstabFunction (u - 1))
      (Set.Ioi 2) := by
    apply continuousOn_buchstabFunction.comp
      (continuousOn_id.sub continuousOn_const)
    intro u hu
    change 1 ≤ u - 1
    linarith [Set.mem_Ioi.mp hu]
  have hformula : ContinuousOn
      (fun u : ℝ ↦ (buchstabFunction (u - 1) - buchstabFunction u) / u)
      (Set.Ioi 2) :=
    (hshift.sub hω).div continuousOn_id fun u hu ↦ by
      exact ne_of_gt (by linarith [Set.mem_Ioi.mp hu])
  exact hformula.congr fun u hu ↦
    (hasDerivAt_buchstabFunction (Set.mem_Ioi.mp hu)).deriv

theorem integrableOn_deriv_buchstabFunction :
    IntegrableOn (deriv buchstabFunction) (Set.Ioi 3) := by
  have hmodel : IntegrableOn
      (fun x : ℝ ↦ 2 * (x + (-1)) ^ (-2 : ℝ)) (Set.Ioi 3) :=
    (integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ)) (c := (3 : ℝ))
      (m := (-1 : ℝ)) (by norm_num) (by norm_num)).const_mul 2
  apply hmodel.mono'
  · exact (continuousOn_deriv_buchstabFunction.mono
      (Set.Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx3 : 3 < x := Set.mem_Ioi.mp hx
    rw [Real.norm_eq_abs]
    calc
      |deriv buchstabFunction x| ≤ 2 / (x * (x - 1)) :=
        abs_deriv_buchstabFunction_le_two_div_mul_sub_one hx3
      _ ≤ 2 / ((x - 1) * (x - 1)) := by
        exact div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (by linarith) (by linarith))
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      _ = 2 * (x + (-1)) ^ (-2 : ℝ) := by
        rw [show x + (-1) = x - 1 by ring,
          show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num,
          Real.rpow_intCast]
        norm_num [div_eq_mul_inv, zpow_neg]
        field_simp [show x - 1 ≠ 0 by linarith]

noncomputable def buchstabLimit : ℝ :=
  limUnder atTop buchstabFunction

theorem tendsto_buchstabFunction_atTop :
    Tendsto buchstabFunction atTop (nhds buchstabLimit) := by
  exact tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (a := (3 : ℝ))
    (fun x hx ↦ ((hasDerivAt_buchstabFunction
      (by linarith [Set.mem_Ioi.mp hx])).differentiableAt).hasDerivAt)
    integrableOn_deriv_buchstabFunction

noncomputable def buchstabLaplace (s : ℝ) : ℝ :=
  ∫ u in Set.Ioi (1 : ℝ), buchstabFunction u * Real.exp (-s * u)

theorem measurable_buchstabFunction : Measurable buchstabFunction := by
  have hlow : ContinuousOn buchstabFunction (Set.Iio (1 : ℝ)) := by
    have hz : ∀ u ∈ Set.Iio (1 : ℝ), buchstabFunction u = 0 := by
      intro u hu
      rw [buchstabFunction, if_pos (Set.mem_Iio.mp hu)]
    exact continuousOn_const.congr fun u hu ↦ hz u hu
  have hhigh : ContinuousOn buchstabFunction (Set.Ici (1 : ℝ)) :=
    continuousOn_buchstabFunction
  have hpiece : buchstabFunction = (Set.Ici (1 : ℝ)).piecewise
      buchstabFunction (fun _ ↦ 0) := by
    funext u
    by_cases hu : 1 ≤ u
    · simp [hu]
    · simp [Set.piecewise, hu, buchstabFunction, lt_of_not_ge hu]
  rw [hpiece]
  exact hhigh.measurable_piecewise
    (continuousOn_const.mono (by
      intro u hu
      exact Set.mem_Iio.mpr (lt_of_not_ge hu))) measurableSet_Ici

theorem integrableOn_buchstabLaplace_integrand {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      buchstabFunction u * Real.exp (-s * u)) (Set.Ioi 1) := by
  have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u)) (Set.Ioi 1) :=
    exp_neg_integrableOn_Ioi 1 hs
  apply hexp.mono'
  · have hprod : Measurable (fun u : ℝ ↦
        buchstabFunction u * Real.exp (-s * u)) :=
      measurable_buchstabFunction.mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hprod.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (abs_buchstabFunction_le_one (Set.mem_Ioi.mp hu).le)

private theorem integrableOn_id_mul_exp_neg_mul {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-s * u)) (Set.Ioi 1) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t) * t
  have hf : IntegrableOn f (Set.Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s := (2 : ℝ)) (by norm_num)
    convert h using 1
    funext u
    norm_num [f, Real.rpow_one, mul_comm]
  have hcomp : IntegrableOn (fun u : ℝ ↦ f (s * u)) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff f 0 hs).mpr (by simpa using hf)
  have hscaled : IntegrableOn (fun u : ℝ ↦ s⁻¹ * f (s * u)) (Set.Ioi 0) :=
    Integrable.const_mul hcomp s⁻¹
  have htarget : IntegrableOn (fun u : ℝ ↦
      u * Real.exp (-s * u)) (Set.Ioi 0) := by
    apply hscaled.congr_fun _ measurableSet_Ioi
    intro u hu
    dsimp [f]
    field_simp [hs.ne']
  exact htarget.mono_set (Set.Ioi_subset_Ioi (by norm_num))

private theorem integrableOn_buchstabLaplace_deriv_integrand {s : ℝ}
    (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      -u * buchstabFunction u * Real.exp (-s * u)) (Set.Ioi 1) := by
  have hmodel := integrableOn_id_mul_exp_neg_mul hs
  apply hmodel.mono'
  · have hm : Measurable (fun u : ℝ ↦
        -u * buchstabFunction u * Real.exp (-s * u)) :=
      (measurable_id.neg.mul measurable_buchstabFunction).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_neg, abs_of_pos (by linarith : 0 < u)]
    calc
      u * |buchstabFunction u| * Real.exp (-s * u) ≤
          u * 1 * Real.exp (-s * u) := by
        gcongr
        exact abs_buchstabFunction_le_one hu1
      _ = u * Real.exp (-s * u) := by ring

theorem hasDerivAt_buchstabLaplace {s : ℝ} (hs : 0 < s) :
    HasDerivAt buchstabLaplace
      (∫ u in Set.Ioi (1 : ℝ),
        -(u * buchstabFunction u * Real.exp (-s * u))) s := by
  let P : ℝ → ℝ → ℝ := fun x u ↦
    buchstabFunction u * Real.exp (-x * u)
  let P' : ℝ → ℝ → ℝ := fun x u ↦
    -u * buchstabFunction u * Real.exp (-x * u)
  let b : ℝ → ℝ := fun u ↦
    u * Real.exp (-(s / 2) * u)
  have hsHalf : 0 < s / 2 := by linarith
  have hnhds : Set.Ioi (s / 2) ∈ nhds s := Ioi_mem_nhds (by linarith)
  have hPmeas : ∀ᶠ x in nhds s,
      AEStronglyMeasurable (P x) (volume.restrict (Set.Ioi 1)) := by
    filter_upwards with x
    have hm : Measurable (P x) := by
      unfold P
      exact measurable_buchstabFunction.mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -x * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  have hPint : Integrable (P s) (volume.restrict (Set.Ioi 1)) := by
    change IntegrableOn (P s) (Set.Ioi 1)
    simpa [P] using integrableOn_buchstabLaplace_integrand hs
  have hP'meas : AEStronglyMeasurable (P' s)
      (volume.restrict (Set.Ioi 1)) := by
    have hm : Measurable (P' s) := by
      unfold P'
      exact (measurable_id.neg.mul measurable_buchstabFunction).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  have hbint : Integrable b (volume.restrict (Set.Ioi 1)) := by
    change IntegrableOn b (Set.Ioi 1)
    simpa [b] using integrableOn_id_mul_exp_neg_mul hsHalf
  have hbound : ∀ᵐ u ∂(volume.restrict (Set.Ioi 1)),
      ∀ x ∈ Set.Ioi (s / 2), ‖P' x u‖ ≤ b u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro x hx
    have hu1 : 1 ≤ u := (Set.mem_Ioi.mp hu).le
    have hu0 : 0 ≤ u := zero_le_one.trans hu1
    have hexp : Real.exp (-x * u) ≤ Real.exp (-(s / 2) * u) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Set.mem_Ioi.mp hx]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg hu0, abs_of_pos (Real.exp_pos _)]
    dsimp [P', b]
    calc
      u * |buchstabFunction u| * Real.exp (-x * u) ≤
          u * 1 * Real.exp (-x * u) := by
        gcongr
        exact abs_buchstabFunction_le_one hu1
      _ ≤ u * Real.exp (-(s / 2) * u) := by
        simpa using mul_le_mul_of_nonneg_left hexp hu0
  have hdiff : ∀ᵐ u ∂(volume.restrict (Set.Ioi 1)),
      ∀ x ∈ Set.Ioi (s / 2), HasDerivAt (P · u) (P' x u) x := by
    filter_upwards with u
    intro x hx
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y * u))
        (-u * Real.exp (-x * u)) x := by
      have hinner : HasDerivAt (fun y : ℝ ↦ -y * u) (-u) x := by
        simpa [mul_neg, neg_mul] using (hasDerivAt_id x).mul_const (-u)
      apply hinner.exp.congr_deriv
      ring
    dsimp [P, P']
    have hc := hexp.const_mul (buchstabFunction u)
    apply hc.congr_deriv
    ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := P) (x₀ := s) (s := Set.Ioi (s / 2)) (bound := b)
    hnhds hPmeas hPint hP'meas hbound hbint hdiff
  change HasDerivAt
    (fun n : ℝ ↦ ∫ u in Set.Ioi (1 : ℝ),
      buchstabFunction u * Real.exp (-n * u))
    (∫ u in Set.Ioi (1 : ℝ),
      -(u * buchstabFunction u * Real.exp (-s * u))) s
  simpa [P, P'] using hmain.2

theorem differentiableOn_buchstabLaplace :
    DifferentiableOn ℝ buchstabLaplace (Set.Ioi 0) := by
  intro s hs
  exact DifferentiableAt.differentiableWithinAt
    (hasDerivAt_buchstabLaplace (Set.mem_Ioi.mp hs)).differentiableAt

private theorem integrableOn_buchstabShift_mul_exp {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      buchstabFunction (u - 1) * Real.exp (-s * u)) (Set.Ioi 2) := by
  have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u)) (Set.Ioi 2) :=
    exp_neg_integrableOn_Ioi 2 hs
  apply hexp.mono'
  · have hm : Measurable (fun u : ℝ ↦
        buchstabFunction (u - 1) * Real.exp (-s * u)) :=
      (measurable_buchstabFunction.comp
        (measurable_id.sub measurable_const)).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u - 1 := by linarith [Set.mem_Ioi.mp hu]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (abs_buchstabFunction_le_one hu1)

private theorem integrableOn_mul_buchstab_mul_exp_deriv {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      (u * buchstabFunction u) * (-s * Real.exp (-s * u))) (Set.Ioi 2) := by
  have hbase := integrableOn_buchstabLaplace_deriv_integrand hs
  have hscaled : IntegrableOn (fun u : ℝ ↦
      s * (-u * buchstabFunction u * Real.exp (-s * u))) (Set.Ioi 1) :=
    Integrable.const_mul hbase s
  have hcongr : IntegrableOn (fun u : ℝ ↦
      (u * buchstabFunction u) * (-s * Real.exp (-s * u))) (Set.Ioi 1) := by
    apply hscaled.congr_fun _ measurableSet_Ioi
    intro u hu
    ring
  exact hcongr.mono_set (Set.Ioi_subset_Ioi (by norm_num))

theorem integral_mul_buchstab_mul_exp_Ioi_two {s : ℝ} (hs : 0 < s) :
    (∫ u in Set.Ioi (2 : ℝ),
      (u * buchstabFunction u) * Real.exp (-s * u)) =
      Real.exp (-s * 2) / s +
        (1 / s) * ∫ u in Set.Ioi (2 : ℝ),
          buchstabFunction (u - 1) * Real.exp (-s * u) := by
  let g : ℝ → ℝ := fun u ↦ u * buchstabFunction u
  let g' : ℝ → ℝ := fun u ↦ buchstabFunction (u - 1)
  let e : ℝ → ℝ := fun u ↦ Real.exp (-s * u)
  let e' : ℝ → ℝ := fun u ↦ -s * Real.exp (-s * u)
  have hg : ∀ u ∈ Set.Ioi (2 : ℝ), HasDerivAt g (g' u) u := by
    intro u hu
    exact hasDerivAt_mul_buchstabFunction (Set.mem_Ioi.mp hu)
  have he : ∀ u ∈ Set.Ioi (2 : ℝ), HasDerivAt e (e' u) u := by
    intro u hu
    dsimp [e, e']
    have hinner : HasDerivAt (fun x : ℝ ↦ -s * x) (-s) u := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul (-s)
    apply hinner.exp.congr_deriv
    ring
  have hge' : IntegrableOn (g * e') (Set.Ioi (2 : ℝ)) := by
    change IntegrableOn (fun u : ℝ ↦
      (u * buchstabFunction u) * (-s * Real.exp (-s * u))) (Set.Ioi 2)
    exact integrableOn_mul_buchstab_mul_exp_deriv hs
  have hg'e : IntegrableOn (g' * e) (Set.Ioi (2 : ℝ)) := by
    change IntegrableOn (fun u : ℝ ↦
      buchstabFunction (u - 1) * Real.exp (-s * u)) (Set.Ioi 2)
    exact integrableOn_buchstabShift_mul_exp hs
  have hzero : Tendsto (g * e) (nhdsWithin 2 (Set.Ioi 2))
      (nhds (Real.exp (-s * 2))) := by
    have hω2 : ContinuousAt buchstabFunction 2 :=
      continuousOn_buchstabFunction.continuousAt
        (Ici_mem_nhds (by norm_num))
    have hprod : ContinuousAt (fun u : ℝ ↦
        (u * buchstabFunction u) * Real.exp (-s * u)) 2 :=
      (continuousAt_id.mul hω2).mul
        (Real.continuous_exp.continuousAt.comp
          ((continuousAt_const.mul continuousAt_id)))
    have ht : Tendsto (fun u : ℝ ↦
        (u * buchstabFunction u) * Real.exp (-s * u))
        (nhdsWithin 2 (Set.Ioi 2))
        (nhds ((2 * buchstabFunction 2) * Real.exp (-s * 2))) :=
      hprod.tendsto.mono_left inf_le_left
    change Tendsto (fun u : ℝ ↦
      (u * buchstabFunction u) * Real.exp (-s * u))
      (nhdsWithin 2 (Set.Ioi 2)) (nhds (Real.exp (-s * 2)))
    simpa [buchstabFunction_eq_inv (u := (2 : ℝ))
      (by norm_num) (by norm_num)] using ht
  have hinfty : Tendsto (g * e) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g := fun u : ℝ ↦
      u ^ (1 : ℝ) * Real.exp (-s * u))
    · filter_upwards with u
      exact norm_nonneg _
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu0 : 0 ≤ u := zero_le_one.trans hu
      change ‖(u * buchstabFunction u) * Real.exp (-s * u)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg hu0, abs_of_pos (Real.exp_pos _)]
      calc
        u * |buchstabFunction u| * Real.exp (-s * u) ≤
            u * 1 * Real.exp (-s * u) := by
          gcongr
          exact abs_buchstabFunction_le_one hu
        _ = u ^ (1 : ℝ) * Real.exp (-s * u) := by
          rw [Real.rpow_one, mul_one]
    · exact tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s hs
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul
    hg he hge' hg'e hzero hinfty
  have hleft : (∫ u in Set.Ioi (2 : ℝ), g u * e' u) =
      -s * ∫ u in Set.Ioi (2 : ℝ), g u * e u := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp [e']
    ring
  rw [hleft] at hibp
  dsimp [g, g', e] at hibp ⊢
  have hs0 : s ≠ 0 := hs.ne'
  let A := ∫ u in Set.Ioi (2 : ℝ),
    u * buchstabFunction u * Real.exp (-s * u)
  let B := ∫ u in Set.Ioi (2 : ℝ),
    buchstabFunction (u - 1) * Real.exp (-s * u)
  let E := Real.exp (-s * 2)
  have hAB : s * A = E + B := by
    dsimp [A, B, E]
    linarith [hibp]
  change A = E / s + (1 / s) * B
  calc
    A = (E + B) / s := (eq_div_iff hs0).2 (by simpa [mul_comm] using hAB)
    _ = E / s + (1 / s) * B := by field_simp [hs0]

theorem integral_buchstabShift_mul_exp_Ioi_two {s : ℝ} :
    (∫ u in Set.Ioi (2 : ℝ),
      buchstabFunction (u - 1) * Real.exp (-s * u)) =
      Real.exp (-s) * buchstabLaplace s := by
  let h : ℝ → ℝ := fun u ↦
    buchstabFunction (u - 1) * Real.exp (-s * u)
  calc
    (∫ u in Set.Ioi (2 : ℝ),
        buchstabFunction (u - 1) * Real.exp (-s * u)) =
        ∫ u : ℝ, (Set.Ioi (2 : ℝ)).indicator h u := by
      rw [integral_indicator measurableSet_Ioi]
    _ = ∫ v : ℝ, (Set.Ioi (2 : ℝ)).indicator h (v + 1) := by
      rw [integral_add_right_eq_self]
    _ = ∫ v : ℝ, (Set.Ioi (1 : ℝ)).indicator
        (fun v ↦ Real.exp (-s) *
          (buchstabFunction v * Real.exp (-s * v))) v := by
      apply integral_congr_ae
      filter_upwards with v
      by_cases hv : 1 < v
      · rw [Set.indicator_of_mem (show v + 1 ∈ Set.Ioi (2 : ℝ) by
            exact Set.mem_Ioi.mpr (by linarith)),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hv)]
        dsimp [h]
        rw [show v + 1 - 1 = v by ring,
          show -s * (v + 1) = -s + (-s * v) by ring, Real.exp_add]
        ring_nf
      · rw [Set.indicator_of_notMem (show v + 1 ∉ Set.Ioi (2 : ℝ) by
            intro hv'
            exact hv (by linarith [Set.mem_Ioi.mp hv'])),
          Set.indicator_of_notMem (show v ∉ Set.Ioi (1 : ℝ) by exact hv)]
    _ = ∫ v in Set.Ioi (1 : ℝ), Real.exp (-s) *
          (buchstabFunction v * Real.exp (-s * v)) := by
      rw [integral_indicator measurableSet_Ioi]
    _ = Real.exp (-s) * buchstabLaplace s := by
      rw [integral_const_mul]
      rfl

theorem integral_mul_buchstab_mul_exp_Ioi_one {s : ℝ} (hs : 0 < s) :
    (∫ u in Set.Ioi (1 : ℝ),
      (u * buchstabFunction u) * Real.exp (-s * u)) =
      (Real.exp (-s) / s) * (1 + buchstabLaplace s) := by
  let q : ℝ → ℝ := fun u ↦
    (u * buchstabFunction u) * Real.exp (-s * u)
  have hq1 : IntegrableOn q (Set.Ioi (1 : ℝ)) := by
    have h := (integrableOn_buchstabLaplace_deriv_integrand hs).neg
    apply h.congr_fun _ measurableSet_Ioi
    intro u hu
    dsimp [q]
    ring
  have hq2 : IntegrableOn q (Set.Ioi (2 : ℝ)) :=
    hq1.mono_set (Set.Ioi_subset_Ioi (by norm_num))
  have hsplit := intervalIntegral.integral_interval_add_Ioi hq1 hq2
  have hfinite : (∫ u in (1 : ℝ)..2, q u) =
      ∫ u in (1 : ℝ)..2, Real.exp (-s * u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Set.Icc (1 : ℝ) 2 := by
      simpa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hu
    dsimp [q]
    rw [buchstabFunction_eq_inv hu'.1 hu'.2]
    have hu0 : u ≠ 0 := ne_of_gt (zero_lt_one.trans_le hu'.1)
    field_simp [hu0]
  have hexp1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
      (Set.Ioi 1) := exp_neg_integrableOn_Ioi 1 hs
  have hexp2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
      (Set.Ioi 2) := exp_neg_integrableOn_Ioi 2 hs
  have hexpSplit := intervalIntegral.integral_interval_add_Ioi hexp1 hexp2
  have hexpTail (c : ℝ) :
      (∫ u in Set.Ioi c, Real.exp (-s * u)) = Real.exp (-s * c) / s := by
    have h := integral_exp_mul_Ioi (a := -s) (by linarith) c
    rw [h]
    field_simp [hs.ne']
  rw [hexpTail 1, hexpTail 2] at hexpSplit
  rw [hfinite] at hsplit
  have htail := integral_mul_buchstab_mul_exp_Ioi_two hs
  rw [integral_buchstabShift_mul_exp_Ioi_two] at htail
  dsimp [q] at hsplit ⊢
  rw [htail] at hsplit
  have hs0 : s ≠ 0 := hs.ne'
  field_simp [hs0] at hexpSplit hsplit ⊢
  nlinarith [hsplit, hexpSplit]

theorem buchstabLaplace_nonneg {s : ℝ} : 0 ≤ buchstabLaplace s := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  exact mul_nonneg
    (buchstabFunction_nonneg (Set.mem_Ioi.mp hu).le)
    (Real.exp_pos _).le

theorem buchstabLaplace_ode {s : ℝ} (hs : 0 < s) :
    s * deriv buchstabLaplace s +
      Real.exp (-s) * (1 + buchstabLaplace s) = 0 := by
  have hd := (hasDerivAt_buchstabLaplace hs).deriv
  rw [integral_neg] at hd
  have htotal := integral_mul_buchstab_mul_exp_Ioi_one hs
  rw [hd, htotal]
  field_simp [hs.ne']
  ring

theorem tendsto_buchstabLaplace_atTop :
    Tendsto buchstabLaplace atTop (nhds 0) := by
  apply squeeze_zero' (g := fun s : ℝ ↦ Real.exp (-s))
  · filter_upwards with s
    exact buchstabLaplace_nonneg
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs1
    have hs : 0 < s := zero_lt_one.trans_le hs1
    have hFint := integrableOn_buchstabLaplace_integrand hs
    have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
        (Set.Ioi 1) := exp_neg_integrableOn_Ioi 1 hs
    have hle : buchstabLaplace s ≤
        ∫ u in Set.Ioi (1 : ℝ), Real.exp (-s * u) := by
      apply setIntegral_mono_on hFint hexp measurableSet_Ioi
      intro u hu
      exact mul_le_of_le_one_left (Real.exp_pos _).le
        (buchstabFunction_le_one (Set.mem_Ioi.mp hu).le)
    have heval : (∫ u in Set.Ioi (1 : ℝ), Real.exp (-s * u)) =
        Real.exp (-s) / s := by
      have h := integral_exp_mul_Ioi (a := -s) (by linarith) 1
      rw [h]
      field_simp [hs.ne']
    rw [heval] at hle
    exact hle.trans (div_le_self (Real.exp_pos _).le hs1)
  · exact Real.tendsto_exp_neg_atTop_nhds_zero

theorem one_add_buchstabLaplace_eq_exponentialIntegral {s : ℝ} (hs : 0 < s) :
    1 + buchstabLaplace s = Real.exp
      (∫ t in Set.Ioi s, Real.exp (-t) / t) := by
  exact laplace_ode_solution differentiableOn_buchstabLaplace
    (fun x hx ↦ by linarith [buchstabLaplace_nonneg (s := x)])
    (fun x hx ↦ buchstabLaplace_ode hx)
    tendsto_buchstabLaplace_atTop s hs

theorem buchstabLimit_eq_exp_neg_eulerMascheroniConstant :
    buchstabLimit = Real.exp (-Real.eulerMascheroniConstant) := by
  let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have hzero : Tendsto (fun s : ℝ ↦ s) l (nhds 0) :=
    tendsto_id.mono_left inf_le_left
  have hleft : Tendsto (fun s : ℝ ↦
      s * (1 + buchstabLaplace s)) l (nhds buchstabLimit) := by
    have hab : Tendsto (fun s : ℝ ↦ s * buchstabLaplace s) l
        (nhds buchstabLimit) :=
      laplace_final_value_of_tendsto buchstabFunction buchstabLimit 1
        measurable_buchstabFunction (by norm_num)
        (fun u hu ↦ abs_buchstabFunction_le_one hu)
        tendsto_buchstabFunction_atTop
    have hsum := hzero.add hab
    simpa [mul_add] using hsum
  have hright : Tendsto (fun s : ℝ ↦
      s * (1 + buchstabLaplace s)) l
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
    apply exponentialIntegral_exp_limit.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [one_add_buchstabLaplace_eq_exponentialIntegral hs]
  exact tendsto_nhds_unique hleft hright

end

end ErdosAverageCertificates

end

section

namespace NumberTheoryLean.BuchstabBridge

open MeasureTheory Filter
open scoped Topology
open LinearSieveFunctions

theorem plus_eq_buchstabAux {s : ℝ} (hs : 1 ≤ s) :
    plus (s - 1) = ErdosAverageCertificates.buchstabAux s := by
  apply DelayUniqueness.shifted_unique 1 (fun u => plus (u - 1)) ErdosAverageCertificates.buchstabAux
  · intro u _ hu2
    exact plus_initial (by linarith)
  · intro u hu1 hu2
    exact ErdosAverageCertificates.buchstabAux_eq_one hu1 hu2
  · intro u hu
    simpa only [plus, one_mul] using
      DelayConstruction.delay_integral_of_one_le 1 (u := u - 1) (by linarith)
  · intro u hu
    rw [ErdosAverageCertificates.buchstabAux_eq_one_add_integral hu, one_mul]
    apply congrArg (fun I : ℝ => 1 + I)
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] at ht
    exact ErdosAverageCertificates.buchstabFunction_eq_aux_div ht.1
  · exact hs

theorem plus_div_eq_buchstabFunction {s : ℝ} (hs : 1 ≤ s) :
    plus (s - 1) / s = ErdosAverageCertificates.buchstabFunction s := by
  rw [plus_eq_buchstabAux hs]
  exact (ErdosAverageCertificates.buchstabFunction_eq_aux_div hs).symm

theorem pair_sum_eq_buchstab (A : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    F A s + f A s = A * ErdosAverageCertificates.buchstabFunction s := by
  rw [← plus_div_eq_buchstabFunction hs, f_eq_difference]
  unfold F
  have hs0 : s ≠ 0 := by linarith
  field_simp
  ring

noncomputable def sieveA : ℝ := 2 * Real.exp Real.eulerMascheroniConstant

theorem sieveA_pos : 0 < sieveA := by unfold sieveA; positivity

theorem sieveA_gt_two : 2 < sieveA := by
  have hgamma : 0 < Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hexp : 1 < Real.exp Real.eulerMascheroniConstant := Real.one_lt_exp_iff.mpr hgamma
  unfold sieveA
  linarith

theorem sieveA_normalization : sieveA * Real.exp (-Real.eulerMascheroniConstant) = 2 := by
  unfold sieveA
  rw [mul_assoc, ← Real.exp_add]
  simp

theorem normalized_pair_sum_tendsto_two :
    Tendsto (fun s : ℝ => F sieveA s + f sieveA s) atTop (𝓝 2) := by
  have hlim := ErdosAverageCertificates.tendsto_buchstabFunction_atTop.const_mul sieveA
  rw [ErdosAverageCertificates.buchstabLimit_eq_exp_neg_eulerMascheroniConstant,
    sieveA_normalization] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  exact (pair_sum_eq_buchstab sieveA hs).symm

theorem pair_gap_tendsto_zero (A : ℝ) :
    Tendsto (fun s : ℝ => F A s - f A s) atTop (𝓝 0) := by
  have hshift : Tendsto (fun s : ℝ => s - 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b + 1, fun s hs => by linarith⟩
  have hrho := DickmanDecay.rho_tendsto_zero.comp hshift
  have hlim := (hrho.const_mul A).mul (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0))
  simp only [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  rw [gap_identity A hs, div_eq_mul_inv]
  rfl

theorem normalized_F_tendsto_one : Tendsto (F sieveA) atTop (𝓝 1) := by
  have hlim := (normalized_pair_sum_tendsto_two.add (pair_gap_tendsto_zero sieveA)).div_const 2
  norm_num at hlim
  apply hlim.congr
  intro s
  ring

theorem normalized_f_tendsto_one : Tendsto (f sieveA) atTop (𝓝 1) := by
  have hlim := (normalized_pair_sum_tendsto_two.sub (pair_gap_tendsto_zero sieveA)).div_const 2
  norm_num at hlim
  apply hlim.congr
  intro s
  ring

end NumberTheoryLean.BuchstabBridge

end

end Erdos970

end OAI

namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.NormalizedDeficits

open Filter Set
open scoped Topology
open LinearSieveFunctions BuchstabBridge

noncomputable def lowerDeficit (s : ℝ) : ℝ := 1 - f sieveA s
noncomputable def upperDeficit (s : ℝ) : ℝ := F sieveA s - 1
noncomputable def gap (s : ℝ) : ℝ := F sieveA s - f sieveA s

theorem deficit_sum (s : ℝ) : lowerDeficit s + upperDeficit s = gap s := by
  unfold lowerDeficit upperDeficit gap
  ring

theorem lowerDeficit_continuous : Continuous lowerDeficit :=
  continuous_const.sub (f_continuous sieveA)

theorem upperDeficit_continuousOn : ContinuousOn upperDeficit (Ici 1) :=
  ((F_continuousOn sieveA).mono (by intro s hs; change 0 < s; exact lt_of_lt_of_le zero_lt_one hs)).sub continuousOn_const

theorem gap_pos {s : ℝ} (hs : 1 ≤ s) : 0 < gap s :=
  LinearSieveFunctions.gap_pos sieveA_pos hs

theorem lowerDeficit_mass_deriv {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => t * lowerDeficit t) (-upperDeficit (s - 1)) s := by
  convert! (hasDerivAt_id s).sub (mass_f_hasDerivAt sieveA hs) using 1
  · ext t
    change t * (1 - f sieveA t) = t - t * f sieveA t
    ring
  · simp only [upperDeficit]
    ring

theorem upperDeficit_mass_deriv {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => t * upperDeficit t) (-lowerDeficit (s - 1)) s := by
  convert! (mass_F_hasDerivAt sieveA hs).sub (hasDerivAt_id s) using 1
  · ext t
    change t * (F sieveA t - 1) = t * F sieveA t - t
    ring
  · simp only [lowerDeficit]
    ring

theorem lowerDeficit_tendsto_zero : Tendsto lowerDeficit atTop (𝓝 0) := by
  convert! normalized_f_tendsto_one.const_sub 1 using 1
  simp

theorem upperDeficit_tendsto_zero : Tendsto upperDeficit atTop (𝓝 0) := by
  convert! normalized_F_tendsto_one.sub_const 1 using 1
  simp

theorem deficits_pos {s : ℝ} (hs : 1 ≤ s) : 0 < lowerDeficit s ∧ 0 < upperDeficit s := by
  apply PairedDeficitPositivity.paired_pos lowerDeficit_continuous.continuousOn
    upperDeficit_continuousOn ?_ ?_ ?_ (fun _ h => lowerDeficit_mass_deriv h)
    (fun _ h => upperDeficit_mass_deriv h) lowerDeficit_tendsto_zero upperDeficit_tendsto_zero s hs
  · intro t ht
    simp only [lowerDeficit, f_initial sieveA ht.2, sub_zero, zero_lt_one]
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    change 0 < F sieveA t - 1
    rw [F_initial sieveA ht0 (by linarith [ht.2])]
    have h := (lt_div_iff₀ ht0).mpr (show 1 * t < sieveA by linarith [sieveA_gt_two, ht.2])
    linarith
  · intro t ht
    rw [deficit_sum]
    exact gap_pos ht
end NumberTheoryLean.NormalizedDeficits
end
end Erdos970
end OAI

/- Finite inclusion-exclusion with costs determined by the Euler product. -/

namespace SixthRootSieve

open Finset Filter MeasureTheory
open scoped Classical BigOperators Topology

noncomputable section

abbrev Eligible (p : ℕ) : Prop := Nat.Prime p ∧ p ≠ 2

def primes (n : ℕ) : Finset ℕ := (Nat.primesLE n).erase 2

@[simp] lemma mem_primes {p n : ℕ} : p ∈ primes n ↔ p ≤ n ∧ Eligible p := by
  simp only [primes, Eligible, mem_erase, Nat.mem_primesLE]
  tauto

lemma primes_succ (n : ℕ) : primes (n + 1) =
    if Eligible (n + 1) then insert (n + 1) (primes n) else primes n := by
  have hn : n + 1 ∉ primes n := by simp
  by_cases h : Eligible (n + 1)
  · rw [if_pos h]
    ext p
    by_cases hp : p = n + 1
    · subst p
      simp only [mem_primes, le_refl, true_and, mem_insert_self, iff_true]
      exact h
    · simp only [mem_insert, hp, false_or, mem_primes]
      have : p ≤ n + 1 ↔ p ≤ n := by omega
      rw [this]
  · rw [if_neg h]
    ext p
    by_cases hp : p = n + 1
    · subst p
      simp [h, hn]
    · simp only [mem_primes]
      have : p ≤ n + 1 ↔ p ≤ n := by omega
      rw [this]

lemma primes_mono : Monotone primes := by
  intro a b hab p hp
  exact mem_primes.mpr ⟨(mem_primes.mp hp).1.trans hab, (mem_primes.mp hp).2⟩

noncomputable def g (p : ℕ) : ℝ := ((p.totient : ℝ))⁻¹

lemma eligible_three {p : ℕ} (hp : Eligible p) : 3 ≤ p := by
  have := hp.1.two_le
  have := hp.2
  omega

lemma g_eq {p : ℕ} (hp : p.Prime) : g p = ((p : ℝ) - 1)⁻¹ := by
  simp [g, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le]

lemma g_bounds {p : ℕ} (hp : Eligible p) : 0 < g p ∧ g p < 1 := by
  rw [g_eq hp.1]
  have : (3 : ℝ) ≤ p := by exact_mod_cast eligible_three hp
  exact ⟨inv_pos.mpr (by linarith), (inv_lt_one₀ (by linarith)).mpr (by linarith)⟩

noncomputable def volume (n : ℕ) : ℝ := ∏ p ∈ primes n, (1 - g p)

lemma volume_pos (n : ℕ) : 0 < volume n :=
  prod_pos fun _ hp => sub_pos.mpr (g_bounds (mem_primes.mp hp).2).2

lemma volume_succ (n : ℕ) : volume (n + 1) =
    if Eligible (n + 1) then (1 - g (n + 1)) * volume n else volume n := by
  have hn : n + 1 ∉ primes n := by simp
  unfold volume
  rw [primes_succ]
  by_cases h : Eligible (n + 1)
  · rw [if_pos h, if_pos h, prod_insert hn]
  · rw [if_neg h, if_neg h]

lemma volume_antitone : Antitone volume := by
  apply antitone_nat_of_succ_le
  intro n
  rw [volume_succ]
  split_ifs with h
  · nlinarith only [(volume_pos n).le, (g_bounds h).1.le,
      mul_nonneg (volume_pos n).le (g_bounds h).1.le]
  · rfl

/-- The selected subsets index the signed coefficients. The upper weight omits
    the subtraction when the next prime would leave too little budget. -/
noncomputable def family (base : ℕ) (upper : Bool) (budget : ℝ) :
    ℕ → Finset (Finset ℕ)
  | 0 => (primes base).powerset
  | i + 1 =>
    let p := base + i + 1
    let v := volume (base + i)
    if Eligible p ∧ (upper = false ∨ 3 ≤ budget * v) then
      family base upper budget i ∪
        (family base (!upper) (budget - v⁻¹) i).image (insert p)
    else family base upper budget i

lemma family_subset {base i : ℕ} {u : Bool} {t : ℝ} {S : Finset ℕ}
    (hS : S ∈ family base u t i) : S ⊆ primes (base + i) := by
  induction i generalizing u t S with
  | zero => simpa [family] using hS
  | succ i ih =>
    have he : base + (i + 1) = base + i + 1 := Nat.add_assoc .. |>.symm
    rw [family] at hS
    split_ifs at hS with h
    · rw [he, primes_succ, if_pos h.1]
      rcases mem_union.mp hS with hs | hs
      · exact (ih hs).trans (subset_insert ..)
      · obtain ⟨T, ht, rfl⟩ := mem_image.mp hs
        exact insert_subset_insert _ (ih ht)
    · exact (ih hS).trans (primes_mono (by omega))

noncomputable def weightSum (base : ℕ) (u : Bool) (t : ℝ) (i : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ S ∈ family base u t i, ∏ p ∈ S, (-a p)

lemma weightSum_zero (base : ℕ) (u : Bool) (t : ℝ) (a : ℕ → ℝ) :
    weightSum base u t 0 a = ∏ p ∈ primes base, (1 - a p) := by
  simp [weightSum, family, sub_eq_add_neg, add_comm (1 : ℝ), Finset.prod_add]

lemma weightSum_succ (base : ℕ) (u : Bool) (t : ℝ) (i : ℕ) (a : ℕ → ℝ) :
    let p := base + i + 1
    let v := volume (base + i)
    weightSum base u t (i + 1) a =
      if Eligible p ∧ (u = false ∨ 3 ≤ t * v) then
        weightSum base u t i a - a p * weightSum base (!u) (t - v⁻¹) i a
      else weightSum base u t i a := by
  dsimp only
  let p := base + i + 1
  change _ = if Eligible p ∧ _ then _ else _
  have hn (S : Finset ℕ) (hS : S ⊆ primes (base + i)) : p ∉ S :=
    fun hp => by have := (mem_primes.mp (hS hp)).1; dsimp [p] at this; omega
  rw [weightSum, family]
  split_ifs with h
  · have hdis : Disjoint (family base u t i)
        ((family base (!u) (t - (volume (base+i))⁻¹) i).image (insert p)) := by
      apply Finset.disjoint_left.mpr
      intro S hS hT
      obtain ⟨T, _, rfl⟩ := mem_image.mp hT
      exact hn _ (family_subset hS) (mem_insert_self ..)
    rw [sum_union hdis, sum_image]
    · simp only [weightSum]
      simp_rw [sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
      congr 1
      apply sum_congr rfl
      intro S hS
      exact prod_insert (hn _ (family_subset hS))
    · intro S hS T hT he
      have h := congrArg (fun U : Finset ℕ => U.erase p) he
      simpa only [erase_insert (hn _ (family_subset hS)), erase_insert (hn _ (family_subset hT))] using h
  · rfl

lemma pointwise (base i : ℕ) (a : ℕ → ℝ) (ha : ∀ p, a p = 0 ∨ a p = 1) :
    (∀ t, weightSum base false t i a ≤ ∏ p ∈ primes (base + i), (1 - a p)) ∧
      (∀ t, (∏ p ∈ primes (base + i), (1 - a p)) ≤ weightSum base true t i a) := by
  induction i with
  | zero => simp [weightSum_zero]
  | succ i ih =>
    let p := base + i + 1
    have hn : p ∉ primes (base + i) := by simp [p]
    have he : base + (i + 1) = p := by simp [p, Nat.add_assoc]
    have hV : 0 ≤ ∏ q ∈ primes (base + i), (1 - a q) :=
      prod_nonneg fun q _ => by rcases ha q with h | h <;> simp [h]
    constructor <;> intro t <;> rw [weightSum_succ, he, primes_succ] <;> by_cases hp : Eligible p
    · rw [if_pos (show Eligible p ∧ (false = false ∨ 3 ≤ t * volume (base + i)) from
          ⟨hp, Or.inl rfl⟩), if_pos hp, prod_insert hn]
      rcases ha (base + i + 1) with h | h
      · have hp0 : a p = 0 := h
        simpa only [h, hp0, zero_mul, sub_zero, one_mul] using ih.1 t
      · have hp1 : a p = 1 := h
        have h1 := ih.1 t
        have h2 := ih.2 (t - (volume (base+i))⁻¹)
        simp only [h, hp1, Bool.not_false, sub_self, zero_mul, one_mul]
        linarith
    · rw [if_neg (show ¬(Eligible p ∧ (false = false ∨ 3 ≤ t * volume (base + i))) from
          fun h => hp h.1), if_neg hp]
      exact ih.1 t
    · rw [if_pos hp, prod_insert hn]
      simp only [Bool.true_eq_false, false_or, Bool.not_true]
      rcases ha (base + i + 1) with h | h
      · have hp0 : a p = 0 := h
        simp only [h, hp0, zero_mul, sub_zero, one_mul, ite_self]
        exact ih.2 t
      · have hp1 : a p = 1 := h
        have h1 := ih.2 t
        have h2 := ih.1 (t - (volume (base+i))⁻¹)
        simp only [h, hp1, sub_self, zero_mul, one_mul]
        split_ifs <;> linarith
    · rw [if_neg (show ¬(Eligible p ∧ (true = false ∨ 3 ≤ t * volume (base + i))) from
          fun h => hp h.1), if_neg hp]
      exact ih.2 t

noncomputable def cost (base : ℕ) (p : ℕ) : ℝ :=
  if p ≤ base then 0 else (volume (p - 1))⁻¹

lemma family_cost {base i : ℕ} {u : Bool} {t : ℝ} (ht : (if u then 1 else 2) ≤ t * volume (base + i))
    {S : Finset ℕ} (hS : S ∈ family base u t i) : ∑ p ∈ S, cost base p ≤ t := by
  induction i generalizing u t S with
  | zero =>
    have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_left (le_trans (by split_ifs <;> norm_num) ht) (volume_pos _)
    have hz : ∀ p ∈ S, cost base p = 0 := fun p hp =>
      if_pos (mem_primes.mp (family_subset hS hp)).1
    simpa [sum_eq_zero hz] using ht0
  | succ i ih =>
    let p := base + i + 1
    let v := volume (base + i)
    have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_left (le_trans (by split_ifs <;> norm_num) ht) (volume_pos _)
    have hv : 0 < v := volume_pos _
    have ht' : (if u then 1 else 2) ≤ t * v :=
      ht.trans (mul_le_mul_of_nonneg_left (volume_antitone (by omega)) ht0)
    rw [family] at hS
    split_ifs at hS with h
    · rcases mem_union.mp hS with hs | hs
      · exact ih ht' hs
      · obtain ⟨T, hT, rfl⟩ := mem_image.mp hs
        have hTn : p ∉ T := fun hp => by have := (mem_primes.mp (family_subset hT hp)).1; dsimp [p] at this; omega
        have hchild : (if !u then 1 else 2) ≤ (t - v⁻¹) * v := by
          rw [sub_mul, inv_mul_cancel₀ hv.ne']
          cases u <;> simp_all <;> linarith
        rw [sum_insert hTn, show cost base p = v⁻¹ by
          simp [cost, p, show ¬base+i+1 ≤ base by omega, v]]
        have hle := ih hchild hT
        linarith
    · exact ih ht' hS

end
end SixthRootSieve

/- Model mass for the Euler-product costs. -/

namespace SixthRootSieve

open Finset Set Filter
open scoped Classical Topology BigOperators
open OAI.Erdos970.NumberTheoryLean.LinearSieveFunctions
open OAI.Erdos970.NumberTheoryLean.BuchstabBridge
open OAI.Erdos970.NumberTheoryLean.NormalizedDeficits

private lemma lower_nonneg (s : ℝ) : 0 ≤ lowerDeficit s := by
  by_cases hs : 1 ≤ s
  · exact (deficits_pos hs).1.le
  · simp [lowerDeficit, f_initial _ (by linarith : s ≤ 2)]

private lemma upper_mass_deriv {s : ℝ} (hs : 1 < s) :
    HasDerivAt (fun t => t * upperDeficit t) (-lowerDeficit (s - 1)) s := by
  by_cases hs2 : 2 < s
  · exact upperDeficit_mass_deriv hs2
  · have heq : (fun t => t * upperDeficit t) =ᶠ[𝓝 s] (fun t => sieveA - t) := by
      filter_upwards [Ioo_mem_nhds (show 0 < s by linarith) (show s < 3 by linarith)] with t ht
      change t * (F sieveA t - 1) = sieveA - t
      rw [F_initial sieveA ht.1 ht.2.le]
      field_simp [ne_of_gt ht.1]
    have h := ((hasDerivAt_const s sieveA).sub (hasDerivAt_id s)).congr_of_eventuallyEq heq
    convert! h using 1
    simp only [lowerDeficit, f_initial sieveA (s := s - 1) (by linarith), sub_zero, zero_sub]

private lemma mass_antitone {a b : ℝ} {e : ℝ → ℝ} (hc : ContinuousOn e (Icc a b))
    {H : ℝ → ℝ} (hd : ∀ s ∈ Ioo a b, HasDerivAt (fun t => t * e t) (-H s) s)
    (hn : ∀ s ∈ Ioo a b, 0 ≤ H s) (hab : a ≤ b) : b * e b ≤ a * e a := by
  have hw := antitoneOn_of_deriv_nonpos (f := fun t => t * e t) (convex_Icc a b)
    (continuousOn_id.mul hc) (by
      rw [interior_Icc]
      intro t ht
      exact (hd t ht).differentiableAt.differentiableWithinAt) (by
      rw [interior_Icc]
      intro t ht
      rw [(hd t ht).deriv]
      exact neg_nonpos.mpr (hn t ht))
  exact hw ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private lemma lower_antitone : Antitone lowerDeficit := by
  have h {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : lowerDeficit b ≤ lowerDeficit a := by
    have hmass := mass_antitone (e := lowerDeficit) lowerDeficit_continuous.continuousOn
      (fun s hs => lowerDeficit_mass_deriv (ha.trans_lt hs.1))
      (fun s hs => (deficits_pos (s := s-1) (by linarith [hs.1])).2.le) hab
    apply le_of_mul_le_mul_left ?_ (by linarith : 0 < a)
    exact (mul_le_mul_of_nonneg_right hab (lower_nonneg b)).trans hmass
  intro a b hab
  by_cases ha : 2 ≤ a
  · exact h ha hab
  · have hea : lowerDeficit a = 1 := by simp [lowerDeficit, f_initial _ (by linarith : a ≤ 2)]
    by_cases hb : 2 ≤ b
    · rw [hea]
      have h2 : lowerDeficit 2 = 1 := by simp [lowerDeficit, f_initial _ le_rfl]
      exact (h le_rfl hb).trans (le_of_eq h2)
    · have heb : lowerDeficit b = 1 := by simp [lowerDeficit, f_initial _ (by linarith : b ≤ 2)]
      rw [hea, heb]

private lemma upper_antitone : AntitoneOn upperDeficit (Ici 1) := by
  intro a ha b hb hab
  have ha' : 1 ≤ a := ha
  have hmass := mass_antitone (e := upperDeficit)
    (upperDeficit_continuousOn.mono fun t ht => ha'.trans ht.1)
    (fun s hs => upper_mass_deriv (ha'.trans_lt hs.1))
    (fun s _ => lower_nonneg (s-1)) hab
  apply le_of_mul_le_mul_left ?_ (by linarith : 0 < a)
  exact (mul_le_mul_of_nonneg_right hab (deficits_pos hb).2.le).trans hmass

private lemma deficit_step {t v w : ℝ} {e opp : ℝ → ℝ} (ht : 0 < t) (hwv : w ≤ v)
    (hc : ContinuousOn e (Icc (t*w) (t*v)))
    (hd : ∀ s ∈ Ioo (t*w) (t*v), HasDerivAt (fun u => u * e u) (-opp (s - 1)) s)
    (hm : ∀ s ∈ Ioo (t*w) (t*v), opp (t*v-1) ≤ opp (s-1)) :
    v * e (t*v) + (v-w) * opp (t*v-1) ≤ w * e (t*w) := by
  let k := opp (t*v-1)
  have he : ContinuousOn (fun s => e s + k) (Icc (t*w) (t*v)) := hc.add continuousOn_const
  have hder (s : ℝ) (hs : s ∈ Ioo (t*w) (t*v)) :
      HasDerivAt (fun u => u * (e u + k)) (-(opp (s-1)-k)) s := by
    have hh := (hd s hs).add ((hasDerivAt_id s).mul_const k)
    have heq : (fun u => u * (e u + k)) =
        ((fun u => u * e u) + fun u => id u * k) := by
      funext u
      simp [mul_add]
    rw [heq]
    rw [show -(opp (s-1)-k) = -opp (s-1) + 1*k by ring]
    exact hh
  have hmass := mass_antitone he hder (fun s hs => sub_nonneg.mpr (hm s hs))
    (mul_le_mul_of_nonneg_left hwv ht.le)
  apply le_of_mul_le_mul_left ?_ ht
  calc
    t * (v * e (t*v) + (v-w) * opp (t*v-1)) = (t*v) * (e (t*v) + k) - (t*w)*k := by
      dsimp [k]; ring
    _ ≤ (t*w) * (e (t*w) + k) - (t*w)*k := sub_le_sub_right hmass _
    _ = t * (w * e (t*w)) := by ring

lemma model_bounds (base i : ℕ) :
    (∀ t, 2 ≤ t * volume (base + i) →
      volume (base + i) - weightSum base false t i g ≤
        volume (base + i) * lowerDeficit (t * volume (base + i))) ∧
    (∀ t, 1 ≤ t * volume (base + i) →
      weightSum base true t i g - volume (base + i) ≤
        volume (base + i) * upperDeficit (t * volume (base + i))) := by
  induction i with
  | zero =>
    have he (u : Bool) (t : ℝ) : weightSum base u t 0 g = volume base := weightSum_zero base u t g
    constructor <;> intro t ht <;> simp only [Nat.add_zero, he, sub_self]
    · exact mul_nonneg (volume_pos _).le (lower_nonneg _)
    · exact mul_nonneg (volume_pos _).le (deficits_pos ht).2.le
  | succ i ih =>
    let v := volume (base + i)
    let w := volume (base + (i + 1))
    let p := base + i + 1
    have hpw : w = if Eligible p then (1 - g p) * v else v := by
      simpa only [w, v, p, ← Nat.add_assoc] using volume_succ (base+i)
    have hwv : w ≤ v := volume_antitone (Nat.le_succ _)
    have hv : 0 < v := volume_pos _
    have hw : 0 < w := volume_pos _
    have htv (t : ℝ) (c : ℝ) (hc : 0 < c) (ht : c ≤ t*w) : 0 < t ∧ c ≤ t*v := by
      have ht0 := pos_of_mul_pos_left (hc.trans_le ht) hw.le
      exact ⟨ht0, ht.trans (mul_le_mul_of_nonneg_left hwv ht0.le)⟩
    have hchild (t : ℝ) : (t - v⁻¹) * v = t * v - 1 := by
      rw [sub_mul, inv_mul_cancel₀ hv.ne']
    constructor <;> intro t ht
    · change 2 ≤ t*w at ht
      obtain ⟨ht0, htv'⟩ := htv t 2 (by norm_num) ht
      rw [weightSum_succ]
      by_cases hp : Eligible p
      · rw [if_pos (show Eligible p ∧ (false = false ∨ 3 ≤ t * v) from ⟨hp, Or.inl rfl⟩)]
        have hg := (g_bounds hp).1.le
        have hvw : v - w = g p * v := by rw [hpw, if_pos hp]; ring
        have h1 := ih.1 t htv'
        have h2 := ih.2 (t-v⁻¹) (by rw [hchild]; linarith)
        change weightSum base true (t-v⁻¹) i g - v ≤ v * upperDeficit ((t-v⁻¹)*v) at h2
        rw [hchild] at h2
        have hs := deficit_step ht0 hwv lowerDeficit_continuous.continuousOn
          (fun s hs => lowerDeficit_mass_deriv (ht.trans_lt hs.1))
          (fun s hs => upper_antitone (by change 1 ≤ s-1; linarith [hs.1])
            (by change 1 ≤ t*v-1; linarith) (by linarith [hs.2]))
        change w - (weightSum base false t i g - g p * weightSum base true (t-v⁻¹) i g) ≤ _
        change v - weightSum base false t i g ≤ _ at h1
        rw [hvw] at hs
        exact (show _ ≤ v * lowerDeficit (t*v) + (g p*v) * upperDeficit (t*v-1) by
          linarith only [h1, mul_le_mul_of_nonneg_left h2 hg, hvw]).trans hs
      · rw [if_neg (fun h => hp h.1)]
        change w - _ ≤ w * lowerDeficit (t*w)
        rw [hpw, if_neg hp]
        exact ih.1 t htv'
    · change 1 ≤ t*w at ht
      obtain ⟨ht0, htv'⟩ := htv t 1 (by norm_num) ht
      rw [weightSum_succ]
      by_cases hp : Eligible p
      · have hg := (g_bounds hp).1.le
        have hvw : v - w = g p * v := by rw [hpw, if_pos hp]; ring
        have h1 := ih.2 t htv'
        change weightSum base true t i g - v ≤ _ at h1
        have hs := deficit_step ht0 hwv
          (upperDeficit_continuousOn.mono fun s hs => ht.trans hs.1)
          (fun s hs => upper_mass_deriv (ht.trans_lt hs.1))
          (fun _ hs => lower_antitone (by linarith [hs.2]))
        rw [hvw] at hs
        by_cases h3 : 3 ≤ t*v
        · rw [if_pos (show Eligible p ∧ (true = false ∨ 3 ≤ t*v) from ⟨hp, Or.inr h3⟩)]
          have h2 := ih.1 (t-v⁻¹) (by rw [hchild]; linarith)
          change v - weightSum base false (t-v⁻¹) i g ≤ v * lowerDeficit ((t-v⁻¹)*v) at h2
          rw [hchild] at h2
          change weightSum base true t i g - g p * weightSum base false (t-v⁻¹) i g - w ≤ _
          exact (show _ ≤ v * upperDeficit (t*v) + (g p*v) * lowerDeficit (t*v-1) by
            linarith only [h1, mul_le_mul_of_nonneg_left h2 hg, hvw]).trans hs
        · rw [if_neg (show ¬(Eligible p ∧ (true = false ∨ 3 ≤ t*v)) from by simp [h3])]
          have he : lowerDeficit (t*v-1) = 1 := by
            simp [lowerDeficit, f_initial _ (by linarith : t*v-1 ≤ 2)]
          rw [he, mul_one] at hs
          change weightSum base true t i g - w ≤ _
          exact (show _ ≤ v * upperDeficit (t*v) + g p*v by linarith only [h1, hvw]).trans hs
      · rw [if_neg (fun h => hp h.1)]
        change _ - w ≤ w * upperDeficit (t*w)
        rw [hpw, if_neg hp]
        exact ih.2 t htv'

lemma model_lower (base i : ℕ) {t : ℝ} (ht : 2 ≤ t * volume (base + i)) :
    volume (base + i) * f sieveA (t * volume (base + i)) ≤ weightSum base false t i g := by
  have h := (model_bounds base i).1 t ht
  unfold lowerDeficit at h
  linarith only [h]

end SixthRootSieve

/- Asymptotic density and the size of the prime band. -/

namespace SixthRootSieve

open Finset Filter Real
open scoped Classical Topology BigOperators

noncomputable section

noncomputable def twinProduct (n : ℕ) : ℝ := ∏ p ∈ primes n, (1 - ((p:ℝ) - 1)⁻¹ ^ 2)

private lemma correction_pos {p : ℕ} (hp : Eligible p) : 0 < 1 - ((p:ℝ) - 1)⁻¹ ^ 2 := by
  have h := g_bounds hp
  rw [g_eq hp.1] at h
  nlinarith [mul_pos (sub_pos.mpr h.2) (show 0 < 1 + ((p:ℝ) - 1)⁻¹ by linarith [h.1])]

private lemma correction_antitone : Antitone twinProduct := by
  intro a b hab
  exact prod_le_prod_of_subset_of_le_one (primes_mono hab)
    (fun p hp => (correction_pos (mem_primes.mp hp).2).le) (fun p _ _ => by nlinarith)

private lemma one_sub_sum_le_prod (S : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ p ∈ S, 0 ≤ a p ∧ a p ≤ 1) :
    1 - (∑ p ∈ S, a p) ≤ ∏ p ∈ S, (1 - a p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [sum_insert hp, prod_insert hp]
    have hp' := ha p (mem_insert_self ..)
    have hS (q : ℕ) (hq : q ∈ S) := ha q (mem_insert_of_mem hq)
    have hsum : 0 ≤ ∑ q ∈ S, a q := sum_nonneg fun q hq => (hS q hq).1
    have h := mul_le_mul_of_nonneg_left (ih hS) (sub_nonneg.mpr hp'.2)
    nlinarith only [h, mul_nonneg hp'.1 hsum]

private lemma reciprocal_tail (n : ℕ) :
    (∑ p ∈ Ioc 100 n, ((p : ℝ) - 1)⁻¹ ^ 2) ≤ (1 : ℝ)/99 := by
  by_cases hn : 100 ≤ n
  · have hset : Ioc 100 n = (Ico 100 n).image (fun p : ℕ => p + 1) := by
      ext p
      simp only [mem_Ioc, mem_image, mem_Ico]
      constructor
      · intro hp
        exact ⟨p-1, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨q, hq, rfl⟩
        omega
    calc
      _ = ∑ p ∈ Ico 100 n, ((p : ℝ))⁻¹ ^ 2 := by
        rw [hset, sum_image]
        · simp
        · intro a _ b _ hab
          change a + 1 = b + 1 at hab
          omega
      _ ≤ ∑ p ∈ Ico 100 n, (((p:ℝ)-1)⁻¹ - (((p+1:ℕ):ℝ)-1)⁻¹) := by
        apply sum_le_sum
        intro p hp
        have hp' : (100 : ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp hp).1
        rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        have h1 : (0 : ℝ) < p := by linarith
        have h2 : (0 : ℝ) < (p:ℝ)-1 := by linarith
        have h : ((p:ℝ)-1)⁻¹ - (p:ℝ)⁻¹ = (p:ℝ)⁻¹ * ((p:ℝ)-1)⁻¹ := by
          field_simp [h1.ne', h2.ne']
          ring
        rw [h, pow_two]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ h2 (by linarith)) (inv_nonneg.mpr h1.le)
      _ = (99 : ℝ)⁻¹ - ((n:ℝ)-1)⁻¹ := by
        have h := sum_Ico_sub (fun p : ℕ => -(((p:ℝ)-1)⁻¹)) hn
        norm_num [sub_neg_eq_add, add_comm, sub_eq_add_neg] at h ⊢
        exact h
      _ ≤ _ := by
        have : (100 : ℝ) ≤ n := by exact_mod_cast hn
        rw [one_div]
        exact sub_le_self _ (inv_nonneg.mpr (by linarith))
  · have he : Ioc 100 n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have := mem_Ioc.mp hp
      omega
    rw [he, sum_empty]
    positivity

private lemma initial_product : (66 : ℝ)/100 ≤ twinProduct 100 := by
  have h : primes 100 = {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97} := by
    decide +kernel
  norm_num [twinProduct, h, Finset.prod_insert]

lemma twinProduct_lower (n : ℕ) : (49 : ℝ)/75 ≤ twinProduct n := by
  by_cases hn : 100 ≤ n
  · let T := primes n \ primes 100
    have hdis : Disjoint (primes 100) T := disjoint_sdiff
    have hU : primes 100 ∪ T = primes n := union_sdiff_of_subset (primes_mono hn)
    have hsub : T ⊆ Ioc 100 n := by
      intro p hp
      obtain ⟨hp', hnp⟩ := mem_sdiff.mp hp
      obtain ⟨hle, hpr⟩ := mem_primes.mp hp'
      exact mem_Ioc.mpr ⟨lt_of_not_ge (fun h => hnp (mem_primes.mpr ⟨h, hpr⟩)), hle⟩
    have hsum : (∑ p ∈ T, ((p : ℝ) - 1)⁻¹ ^ 2) ≤ 1/99 :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans (reciprocal_tail n)
    have hprod : (98 : ℝ)/99 ≤ ∏ p ∈ T, (1 - ((p:ℝ)-1)⁻¹ ^ 2) := by
      apply le_trans (show (98:ℝ)/99 ≤ 1 - (∑ p ∈ T, ((p : ℝ)-1)⁻¹ ^ 2) by linarith only [hsum])
      apply one_sub_sum_le_prod
      intro p hp
      exact ⟨sq_nonneg _, by linarith [(correction_pos (mem_primes.mp (mem_sdiff.mp hp).1).2).le]⟩
    rw [twinProduct, ← hU, prod_union hdis]
    calc
      _ = ((66:ℝ)/100) * (98/99) := by norm_num
      _ ≤ _ := mul_le_mul initial_product hprod (by norm_num) (le_trans (by norm_num) initial_product)
  · exact (show (49:ℝ)/75 ≤ 66/100 by norm_num).trans
      (initial_product.trans (correction_antitone (by omega)))

noncomputable def twinConstant : ℝ := ⨅ n, twinProduct n

lemma twinConstant_lower : (49 : ℝ)/75 ≤ twinConstant := le_ciInf twinProduct_lower

lemma twinProduct_limit : Tendsto twinProduct atTop (𝓝 twinConstant) :=
  tendsto_atTop_ciInf correction_antitone ⟨49/75, fun _ ⟨n, hn⟩ => hn ▸ twinProduct_lower n⟩

noncomputable def K : ℝ := 2 * twinConstant * exp (-eulerMascheroniConstant)

lemma K_pos : 0 < K := by
  have : 0 < twinConstant := lt_of_lt_of_le (by norm_num) twinConstant_lower
  unfold K
  positivity

private lemma volume_formula {n : ℕ} (hn : 2 ≤ n) :
    volume n = 2 * twinProduct n * (∏ p ∈ Nat.primesLE n, (1 - (p:ℝ)⁻¹)) := by
  have htwo : 2 ∈ Nat.primesLE n := Nat.mem_primesLE.mpr ⟨hn, Nat.prime_two⟩
  have he : Nat.primesLE n = insert 2 (primes n) := by
    simp [primes, htwo]
  have ht : 2 ∉ primes n := by simp [mem_primes, Eligible]
  conv_rhs => rw [he, prod_insert ht]
  have hfac (p : ℕ) (hp : p ∈ primes n) :
      1 - g p = (1 - ((p:ℝ) - 1)⁻¹ ^ 2) * (1 - (p:ℝ)⁻¹) := by
    have hpr := (mem_primes.mp hp).2.1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    rw [g_eq hpr]
    field_simp [(show (p:ℝ) ≠ 0 by linarith), (show (p:ℝ)-1 ≠ 0 by linarith)]
    ring
  rw [volume, prod_congr rfl hfac, prod_mul_distrib]
  unfold twinProduct
  push_cast
  ring

lemma volume_limit : Tendsto (fun x : ℝ => log x * volume ⌊x⌋₊) atTop (𝓝 K) := by
  have hp := Mertens.E₃.bound''
  rw [Asymptotics.isEquivalent_iff_tendsto_one] at hp
  · have hz := hp.const_mul (exp (-eulerMascheroniConstant))
    simp only [mul_one] at hz
    have hh := ((twinProduct_limit.comp (tendsto_nat_floor_atTop (α := ℝ))).const_mul 2).mul hz
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    have hx2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    have he : Nat.primesLE ⌊x⌋₊ = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
      ext p
      simp only [Nat.mem_primesLE, mem_filter, mem_Ioc]
      exact ⟨fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
    simp only [Function.comp_apply, Pi.div_apply]
    rw [volume_formula hx2, he]
    field_simp [ne_of_gt (Real.log_pos (by linarith : 1 < x)), Real.exp_ne_zero]
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    exact div_ne_zero (exp_ne_zero _) (ne_of_gt (Real.log_pos (by linarith : 1 < x)))

lemma volume_limit_nat : Tendsto (fun n : ℕ => log n * volume n) atTop (𝓝 K) := by
  simpa only [Function.comp_def, Nat.floor_natCast] using
    volume_limit.comp (tendsto_natCast_atTop_atTop (R := ℝ))

def band (N : ℕ) : Finset ℕ := (Icc ((N+2)/2) N).filter Nat.Prime

lemma band_card (N : ℕ) : ((band N).card : ℝ) = (N.primeCounting : ℝ) - ((N/2).primeCounting : ℝ) := by
  have hU : Nat.primesLE N = Nat.primesLE (N/2) ∪ band N := by
    ext p
    by_cases hp : p.Prime
    · simp [band, Nat.mem_primesLE, hp]
      omega
    · simp [band, Nat.mem_primesLE, hp]
  have hd : Disjoint (Nat.primesLE (N/2)) (band N) := by
    apply disjoint_left.mpr
    intro p hl hb
    have := (Nat.mem_primesLE.mp hl).1
    have := (mem_Icc.mp (mem_filter.mp hb).1).1
    omega
  have h := congrArg Finset.card hU
  rw [card_union_of_disjoint hd, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at h
  have hr : (N.primeCounting : ℝ) = ((N/2).primeCounting : ℝ) + ((band N).card : ℝ) := by exact_mod_cast h
  linarith

lemma band_limit : Tendsto (fun N : ℕ => ((band N).card : ℝ) * log N / N) atTop (𝓝 (1/2)) := by
  have htop : Tendsto (fun N : ℕ => ((N:ℝ)/2)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ) < 1/2)).congr
      (fun N => by ring)
  have hhalf := OMAPNT.tendsto_primeCounting_div.comp htop
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hrat : Tendsto (fun N : ℕ => log N / (log N - log 2)) atTop (𝓝 1) := by
    have h : Tendsto (fun N : ℕ => log 2 / log N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
    have hs := (tendsto_const_nhds (x := (1:ℝ))).sub h |>.inv₀ (by norm_num)
    simp only [sub_zero, inv_one] at hs
    apply hs.congr'
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN
    have hN3 : (3:ℝ) ≤ N := by exact_mod_cast hN
    have hlog0 : 0 < log (N:ℝ) := log_pos (by linarith)
    have hdiff : log 2 < log (N:ℝ) := log_lt_log (by norm_num) (by linarith)
    field_simp [hlog0.ne', (sub_pos.mpr hdiff).ne']
  have hN := OMAPNT.tendsto_primeCounting_nat
  have h := hN.sub ((hhalf.mul hrat).mul_const (1/2 : ℝ))
  norm_num at h ⊢
  apply h.congr'
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN
  have hN3 : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hlog0 := log_pos (show (1:ℝ) < N by linarith)
  have hdiff := log_lt_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) < N by linarith)
  have hfl : ⌊(N:ℝ)/2⌋₊ = N/2 := by simpa using Nat.floor_div_natCast (N:ℝ) 2
  change _ - ((Nat.primeCounting ⌊(N:ℝ)/2⌋₊ : ℝ) / ((N:ℝ)/2 / log ((N:ℝ)/2)) * _) * _ = _
  rw [band_card, hfl, log_div hN0.ne' (by norm_num : (2:ℝ) ≠ 0)]
  field_simp [hN0.ne', hlog0.ne', (sub_pos.mpr hdiff).ne']

end
end SixthRootSieve

/- Passage from subsets of primes to divisibility weights. -/

namespace SixthRootSieve

open Finset Real Filter
open scoped Classical BigOperators Topology

noncomputable section

abbrev primeProduct (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

lemma product_factors {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (primeProduct S).primeFactors = S := Nat.primeFactors_prod hS

lemma product_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : 0 < primeProduct S :=
  prod_pos fun p hp => (hS p hp).pos

lemma product_odd {S : Finset ℕ} (hS : ∀ p ∈ S, Eligible p) : Odd (primeProduct S) := by
  have hpr : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  rw [Nat.odd_iff]
  by_contra hn
  have hh : 2 ∣ primeProduct S := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have he := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hh, (product_pos hpr).ne'⟩
  rw [product_factors hpr] at he
  exact (hS 2 he).2 rfl

lemma product_dvd_iff {S : Finset ℕ} {m : ℕ} (hm : m ≠ 0) :
    (∀ p ∈ S, p.Prime) → (primeProduct S ∣ m ↔ ∀ p ∈ S, p ∣ m) := by
  intro hS
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem id hp).trans h
  · intro h
    have hs : S ⊆ m.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨hS p hp, h p hp, hm⟩
    exact (prod_dvd_prod_of_subset S m.primeFactors id hs).trans (Nat.prod_primeFactors_dvd m)

lemma product_g {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : g (primeProduct S) = ∏ p ∈ S, g p := by
  have h := Nat.totient_mul_prod_primeFactors (primeProduct S)
  rw [product_factors hS, mul_comm (primeProduct S)] at h
  have ht : (primeProduct S).totient  = ∏ p ∈ S, (p-1) := Nat.mul_right_cancel (product_pos hS) h
  have he : (primeProduct S).totient = ∏ p ∈ S, p.totient := by
    rw [ht]
    exact prod_congr rfl fun p hp => (Nat.totient_prime (hS p hp)).symm
  simp only [g, he, Nat.cast_prod, prod_inv_distrib]

lemma product_log {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Real.log (primeProduct S : ℝ) = ∑ p ∈ S, Real.log p := by
  rw [Nat.cast_prod, Real.log_prod]
  exact fun p hp => Nat.cast_ne_zero.mpr (hS p hp).ne_zero

noncomputable def weights (A : Finset (Finset ℕ)) (d : ℕ) : ℝ :=
  if d ∈ A.image primeProduct then (-1) ^ d.primeFactors.card else 0

lemma weights_abs (A : Finset (Finset ℕ)) (d : ℕ) : |weights A d| ≤ 1 := by
  unfold weights
  split_ifs <;> simp [abs_pow]

lemma sum_weights (A : Finset (Finset ℕ)) (D : Finset ℕ)
    (hD : A.image primeProduct ⊆ D) (hA : ∀ S ∈ A, ∀ p ∈ S, p.Prime) (a : ℕ → ℝ) :
    (∑ d ∈ D, weights A d * a d) = ∑ S ∈ A, (-1 : ℝ)^S.card * a (primeProduct S) := by
  have inj : Set.InjOn primeProduct ↑A := by
    intro S hS T hT he
    rw [← product_factors (hA S hS), ← product_factors (hA T hT), he]
  calc
    _ = ∑ d ∈ A.image primeProduct, weights A d * a d := by
      symm
      apply sum_subset hD
      intro d _ hd
      simp [weights, hd]
    _ = ∑ S ∈ A, (-1 : ℝ)^S.card * a (primeProduct S) := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro S hS
      have hm : primeProduct S ∈ A.image primeProduct := mem_image_of_mem _ hS
      rw [weights, if_pos hm, product_factors (hA S hS)]

lemma sum_weights_model (A : Finset (Finset ℕ)) (D : Finset ℕ) (X : ℝ)
    (hD : A.image primeProduct ⊆ D) (hA : ∀ S ∈ A, ∀ p ∈ S, p.Prime) :
    (∑ d ∈ D, weights A d * (X / (d.totient : ℝ))) = X * (∑ S ∈ A, ∏ p ∈ S, (-g p)) := by
  rw [sum_weights A D hD hA, mul_sum]
  apply sum_congr rfl
  intro S hS
  simp only [show ∀ p, -g p = (-1:ℝ) * g p by intro p; ring, prod_mul_distrib, prod_const]
  rw [← product_g (hA S hS)]
  unfold g
  ring

lemma sum_weights_dvd (A : Finset (Finset ℕ)) (D : Finset ℕ) (m : ℕ)
    (hm : m ≠ 0) (hD : A.image primeProduct ⊆ D) (hA : ∀ S ∈ A, ∀ p ∈ S, p.Prime) :
    (∑ d ∈ D, if d ∣ m then weights A d else 0) =
      ∑ S ∈ A, ∏ p ∈ S, (-(if p ∣ m then (1:ℝ) else 0)) := by
  have he (d : ℕ) : (if d ∣ m then weights A d else 0) = weights A d * (if d ∣ m then 1 else 0) := by
    split_ifs <;> simp
  simp_rw [he]
  rw [sum_weights A D hD hA]
  apply sum_congr rfl
  intro S hS
  by_cases h : primeProduct S ∣ m
  · have hh := (product_dvd_iff hm (hA S hS)).mp h
    rw [if_pos h, mul_one]
    rw [← prod_const]
    apply prod_congr rfl
    intro p hp
    rw [if_pos (hh p hp)]
  · rw [if_neg h, mul_zero]
    have he : ∃ p ∈ S, ¬p ∣ m := by
      rw [product_dvd_iff hm (hA S hS)] at h
      push Not at h
      exact h
    obtain ⟨p, hp, hn⟩ := he
    rw [Finset.prod_eq_zero hp (by simp [hn])]

noncomputable def siftingLimit (N : ℕ) : ℝ := ((2:ℝ)*N)^(1/6:ℝ)

lemma siftingLimit_ge (N p : ℕ) : p ≤ ⌊siftingLimit N⌋₊ ↔ p^6 ≤ 2*N := by
  have hn : (0 : ℝ) ≤ (2:ℝ)*N := by positivity
  have hp : (0:ℝ) ≤ p := by positivity
  have hz0 : 0 ≤ siftingLimit N := Real.rpow_nonneg hn _
  have he : siftingLimit N ^ (6:ℝ) = (2:ℝ)*N := by
    rw [siftingLimit, ← Real.rpow_mul hn]
    norm_num
  constructor
  · intro h
    have h' : (p:ℝ) ≤ siftingLimit N := (Nat.cast_le.mpr h).trans (Nat.floor_le hz0)
    have hpow := Real.rpow_le_rpow hp h' (by norm_num : (0:ℝ) ≤ 6)
    rw [he, ← show ((6:ℕ):ℝ) = 6 by norm_num, Real.rpow_natCast] at hpow
    exact_mod_cast hpow
  · intro h
    apply Nat.le_floor
    apply (Real.rpow_le_rpow_iff hp hz0 (by norm_num : (0:ℝ) < 6)).mp
    rw [he, ← show ((6:ℕ):ℝ) = 6 by norm_num, Real.rpow_natCast]
    exact_mod_cast h

lemma pointwise_product (N m : ℕ) (hm : m % 2 = 1) :
    (∏ p ∈ primes ⌊siftingLimit N⌋₊, (1 - (if p ∣ m then (1:ℝ) else 0))) =
      (if ∀ r : ℕ, r.Prime → r^6 ≤ 2*N → ¬ r ∣ m then (1:ℝ) else 0) := by
  have he : (∀ p ∈ primes ⌊siftingLimit N⌋₊, ¬p ∣ m) ↔
      (∀ r : ℕ, r.Prime → r^6 ≤ 2*N → ¬ r ∣ m) := by
    constructor
    · intro h r hr hn hd
      have hr2 : r ≠ 2 := by
        intro h2
        subst r
        have := Nat.dvd_iff_mod_eq_zero.mp hd
        omega
      exact h r (mem_primes.mpr ⟨(siftingLimit_ge N r).mpr hn, hr, hr2⟩) hd
    · intro h p hp
      exact h p (mem_primes.mp hp).2.1 ((siftingLimit_ge N p).mp (mem_primes.mp hp).1)
  rw [← if_congr he rfl rfl]
  split_ifs with h
  · apply prod_eq_one
    intro p hp
    rw [if_neg (h p hp), sub_zero]
  · obtain ⟨p, hp, hd⟩ : ∃ p ∈ primes ⌊siftingLimit N⌋₊, p ∣ m := by push Not at h; exact h
    exact Finset.prod_eq_zero hp (by rw [if_pos hd, sub_self])

end
end SixthRootSieve

/- The cutoff and numerical constant for the sixth-root sieve. -/

namespace SixthRootSieve

open Finset Filter Real
open scoped Classical Topology BigOperators
open OAI.Erdos970.NumberTheoryLean.LinearSieveFunctions (f f_first_formula)
open OAI.Erdos970.NumberTheoryLean.BuchstabBridge (sieveA)

noncomputable section

abbrev s0 : ℝ := 293/100
noncomputable def costMultiplier : ℝ := (1001/1000) * K

private lemma costMultiplier_pos : 0 < costMultiplier := by
  unfold costMultiplier
  exact mul_pos (by norm_num) K_pos

private lemma realLog_top : Tendsto (fun n : ℕ => log n) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

private lemma volume_zero : Tendsto volume atTop (𝓝 0) := by
  have h := volume_limit_nat.div_atTop realLog_top
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  field_simp [ne_of_gt (Real.log_pos (by linarith : 1 < (n:ℝ)))]

private lemma eventual_cost : ∃ A : ℕ, ∀ p : ℕ, A < p →
    log p ≤ costMultiplier * cost A p := by
  have h := volume_limit_nat.add (volume_zero.const_mul (log 2))
  simp only [mul_zero, add_zero] at h
  have hlt : K < costMultiplier := by
    unfold costMultiplier
    linarith only [K_pos]
  have he := h.eventually (gt_mem_nhds hlt)
  obtain ⟨A, hA⟩ := eventually_atTop.mp (he.and (eventually_ge_atTop (1:ℕ)))
  refine ⟨A, fun p hp => ?_⟩
  have hb : A ≤ p-1 := by omega
  obtain ⟨hl, hm⟩ := hA (p-1) hb
  have hm' : (1:ℝ) ≤ ((p-1:ℕ):ℝ) := by exact_mod_cast hm
  have hp0 : 0 < p-1 := by omega
  have hlp : log (p:ℝ) ≤ log ((p-1:ℕ):ℝ) + log 2 := by
    have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hp0' : (0:ℝ) < ((p-1:ℕ):ℝ) := by exact_mod_cast hp0
    rw [add_comm, ← log_mul (by norm_num : (2:ℝ) ≠ 0) hp0'.ne']
    apply log_le_log hp'
    exact_mod_cast (show p ≤ 2*(p-1) by omega)
  rw [cost, if_neg (not_le_of_gt hp), ← div_eq_mul_inv]
  apply (le_div_iff₀ (volume_pos _)).mpr
  have hx := mul_le_mul_of_nonneg_right hlp (volume_pos (p-1)).le
  change log ((p-1:ℕ):ℝ) * volume (p-1) + log 2 * volume (p-1) < costMultiplier at hl
  linarith only [hx, hl]

private lemma log_limit (N : ℕ) (hN : 0 < N) : log (siftingLimit N) = log ((2:ℝ)*N) / 6 := by
  rw [siftingLimit, log_rpow (by positivity)]
  ring

lemma siftingLimit_top : Tendsto siftingLimit atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ) < 2))

private lemma volume_sift_limit : Tendsto (fun N : ℕ => log ((2:ℝ)*N) * volume ⌊siftingLimit N⌋₊)
    atTop (𝓝 (6*K)) := by
  have h := (volume_limit.comp siftingLimit_top).const_mul 6
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  change 6 * (log (siftingLimit N) * volume ⌊siftingLimit N⌋₊) = _
  rw [log_limit N hN]
  ring

private lemma volume_sift_limit' : Tendsto (fun N : ℕ => log (N:ℝ) * volume ⌊siftingLimit N⌋₊)
    atTop (𝓝 (6*K)) := by
  have hzero := (volume_zero.comp (tendsto_nat_floor_atTop.comp siftingLimit_top)).const_mul (log 2)
  simp only [mul_zero] at hzero
  have h := volume_sift_limit.sub hzero
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  change log ((2:ℝ)*N) * volume ⌊siftingLimit N⌋₊ - log 2 * volume ⌊siftingLimit N⌋₊ = _
  rw [log_mul (by norm_num) (by positivity)]
  ring

noncomputable def budget (N : ℕ) : ℝ := s0 / volume ⌊siftingLimit N⌋₊

lemma budget_eq (N : ℕ) : budget N * volume ⌊siftingLimit N⌋₊ = s0 := by
  unfold budget
  exact div_mul_cancel₀ _ (volume_pos _).ne'

lemma eventual_budget (C : ℝ) : ∀ᶠ N : ℕ in atTop,
    C + costMultiplier * budget N ≤ (49/100:ℝ) * log ((2:ℝ)*N) := by
  have htop : Tendsto (fun N : ℕ => log ((2:ℝ)*N)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
      (by norm_num : (0:ℝ) < 2))
  have h0 : Tendsto (fun N : ℕ => C / log ((2:ℝ)*N)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop htop
  have h1 := (tendsto_const_nhds (x := s0)).div volume_sift_limit
    (mul_ne_zero (by norm_num) K_pos.ne')
  have h := h0.add (h1.const_mul costMultiplier)
  have hl : 0 + costMultiplier * (s0/(6*K)) < (49:ℝ)/100 := by
    unfold costMultiplier
    rw [zero_add, ← mul_div_assoc]
    apply (div_lt_iff₀ (mul_pos (by norm_num) K_pos)).mpr
    norm_num [s0]
    linarith only [K_pos]
  have he := h.eventually (gt_mem_nhds hl)
  filter_upwards [he, eventually_gt_atTop (0:ℕ)] with N hN hn
  have hlog : 0 < log ((2:ℝ)*N) := log_pos (by
    have hn' : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hn
    linarith)
  apply (div_le_iff₀ hlog).mp
  change C / log ((2:ℝ)*N) + costMultiplier * (s0 / (log ((2:ℝ)*N) * volume ⌊siftingLimit N⌋₊)) < _ at hN
  convert hN.le using 1
  unfold budget
  field_simp [hlog.ne', (volume_pos _).ne']

private lemma log_const : (656:ℝ)/1000 < log (193/100) := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2/(193/100) by norm_num)
  rw [log_div (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (193/100:ℝ) ≠ 0)] at h
  linarith only [h, Real.log_two_gt_d9]

private lemma sieve_constant : (7:ℝ)/4 < (1/2:ℝ) * (6*K) * f sieveA s0 := by
  rw [f_first_formula sieveA (show 2 ≤ s0 by norm_num) (show s0 ≤ 4 by norm_num)]
  have he : exp (-eulerMascheroniConstant) * exp eulerMascheroniConstant = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  unfold K sieveA
  have hf : (1 / 2 : ℝ) * (6 * (2 * twinConstant * exp (-eulerMascheroniConstant))) *
      (2 * exp eulerMascheroniConstant * log (s0 - 1) / s0) =
      12 * twinConstant * log (s0-1)/s0 := by
    linear_combination (12 * twinConstant * log (s0-1)/s0) * he
  rw [hf, show s0 - 1 = (193:ℝ)/100 by norm_num]
  have h := mul_le_mul twinConstant_lower log_const.le (by norm_num : (0:ℝ) ≤ 656/1000)
    (le_trans (by norm_num) twinConstant_lower)
  norm_num [s0] at h ⊢
  linarith only [h]

lemma eventual_mass : ∀ᶠ N : ℕ in atTop,
    (7:ℝ)/4 * N / (log N)^2 ≤ (band N).card * (volume ⌊siftingLimit N⌋₊ * f sieveA s0) := by
  have h := (band_limit.mul volume_sift_limit').mul_const (f sieveA s0)
  have heft := h.eventually (lt_mem_nhds sieve_constant)
  filter_upwards [heft, eventually_ge_atTop (2:ℕ)] with N hm hN
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hlog : 0 < log (N:ℝ) := log_pos (by linarith)
  change (7:ℝ)/4 < (((band N).card:ℝ) * log N / N) * (log N * volume ⌊siftingLimit N⌋₊) * f sieveA s0 at hm
  apply (div_le_iff₀ (sq_pos_of_pos hlog)).mpr
  have hh := (lt_div_iff₀ hN0).mp (show (7:ℝ)/4 <
      (((band N).card:ℝ) * (volume ⌊siftingLimit N⌋₊ * f sieveA s0)) * (log N)^2 / N from by
        convert hm using 1
        ring)
  exact hh.le

lemma product_in_range {N : ℕ} (hN : 0 < N) {S : Finset ℕ} (hs : ∀ p ∈ S, Eligible p)
    (hlog : log (primeProduct S : ℝ) ≤ (49/100:ℝ) * log ((2:ℝ)*N)) :
    primeProduct S ∈ (Icc 1 (2*N)).filter (fun d : ℕ => Odd d ∧ d^100 ≤ (2*N)^49) := by
  have hd := product_pos (fun p hp => (hs p hp).1)
  have hd' : (0:ℝ) < (primeProduct S : ℝ) := by exact_mod_cast hd
  have hN' : (1:ℝ) ≤ (2:ℝ)*N := by
    have : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    linarith
  have hNp : 0 < (2:ℝ)*N := by linarith
  have hNlog := log_nonneg hN'
  have hle : (primeProduct S : ℝ) ≤ (2:ℝ)*N := (log_le_log_iff hd' hNp).mp (by linarith)
  have hpow : (primeProduct S : ℝ)^100 ≤ ((2:ℝ)*N)^49 := by
    apply (log_le_log_iff (pow_pos hd' _) (pow_pos hNp _)).mp
    rw [log_pow, log_pow]
    change (100:ℝ) * log (primeProduct S:ℝ) ≤ 49 * log ((2:ℝ)*N)
    linarith only [hlog]
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, by exact_mod_cast hle⟩, product_odd hs, by exact_mod_cast hpow⟩

end
end SixthRootSieve

open SixthRootSieve Finset Filter
open scoped Classical Topology BigOperators
open OAI.Erdos970.NumberTheoryLean.LinearSieveFunctions (f)
open OAI.Erdos970.NumberTheoryLean.BuchstabBridge (sieveA)

theorem OMA.solution : OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H1_R1.H1 := by
  obtain ⟨A, hcost⟩ := eventual_cost
  let C := ∑ p ∈ primes A, Real.log p
  have he := (eventual_budget C).and (eventual_mass.and
    ((tendsto_nat_floor_atTop.comp siftingLimit_top).eventually (eventually_ge_atTop A)))
  obtain ⟨B, hB⟩ := eventually_atTop.mp (he.and (eventually_gt_atTop (0:ℕ)))
  refine ⟨B, fun N hN => ?_⟩
  obtain ⟨⟨hbudget, hmass, hzA⟩, hN0⟩ := hB N hN
  let z : ℕ := ⌊siftingLimit N⌋₊
  let i := z - A
  let R := family A false (budget N) i
  let D := (Icc 1 (2*N)).filter (fun d : ℕ => Odd d ∧ d^100 ≤ (2*N)^49)
  change A ≤ z at hzA
  have hz : A + i = z := by dsimp [i]; omega
  have hs (S : Finset ℕ) (hS : S ∈ R) : S ⊆ primes z := by
    rw [← hz]
    exact family_subset hS
  have hs' (S : Finset ℕ) (hS : S ∈ R) (p : ℕ) (hp : p ∈ S) : Eligible p :=
    (mem_primes.mp (hs S hS hp)).2
  have hb' : (2:ℝ) ≤ budget N * volume (A+i) := by
    rw [hz, budget_eq]
    norm_num
  have hD : R.image primeProduct ⊆ D := by
    intro d hd
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
    apply product_in_range hN0 (hs' S hS)
    have hl := family_cost (u := false) (t := budget N) (by simpa using hb') hS
    let L := S.filter (· ≤ A)
    let T := S.filter (A < ·)
    have hsplit : L ∪ T = S := by
      ext p
      simp only [L, T, mem_union, mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h
        exact (le_or_gt p A).elim (fun hle => Or.inl ⟨h, hle⟩) (fun hgt => Or.inr ⟨h, hgt⟩)
    have hdis : Disjoint L T := by
      apply disjoint_left.mpr
      intro p hp hq
      have := (mem_filter.mp hp).2
      have := (mem_filter.mp hq).2
      omega
    have hL : L ⊆ primes A := fun p hp =>
      mem_primes.mpr ⟨(mem_filter.mp hp).2, hs' S hS p (mem_filter.mp hp).1⟩
    have hT : T ⊆ S := filter_subset _ _
    have hcost0 (p : ℕ) : 0 ≤ cost A p := by unfold cost; split_ifs <;> positivity [volume_pos (p-1)]
    rw [product_log (fun p hp => (hs' S hS p hp).1), ← hsplit, sum_union hdis]
    calc
      _ ≤ C + costMultiplier * (∑ p ∈ T, cost A p) := by
        apply add_le_add
        · exact sum_le_sum_of_subset_of_nonneg hL (fun p hp _ =>
            Real.log_nonneg (by exact_mod_cast (mem_primes.mp hp).2.1.pos))
        · rw [mul_sum]
          exact sum_le_sum fun p hp => hcost p (mem_filter.mp hp).2
      _ ≤ C + costMultiplier * budget N := by
        apply add_le_add_right
        exact mul_le_mul_of_nonneg_left
          ((sum_le_sum_of_subset_of_nonneg hT (fun p _ _ => hcost0 p)).trans hl) costMultiplier_pos.le
      _ ≤ _ := hbudget
  change ∃ w : ℕ → ℝ, (∀ d ∈ D, |w d| ≤ 1) ∧ _
  refine ⟨weights R, fun d _ => weights_abs R d, ?_, ?_⟩
  · intro m hm
    have hm0 : m ≠ 0 := by omega
    change (∑ d ∈ D, if d ∣ m then weights R d else 0) ≤ _
    rw [sum_weights_dvd R D m hm0 hD (fun S hS p hp => (hs' S hS p hp).1)]
    let a : ℕ → ℝ := fun p => if p ∣ m then 1 else 0
    have h := (pointwise A i a (by intro p; dsimp [a]; split_ifs <;> simp)).1 (budget N)
    change weightSum A false (budget N) i a ≤ _
    rw [hz, pointwise_product N m hm] at h
    exact h
  · change (7:ℝ)/4 * N / (Real.log N)^2 ≤
        ∑ d ∈ D, weights R d * ((band N).card / (d.totient : ℝ))
    rw [sum_weights_model R D _ hD (fun S hS p hp => (hs' S hS p hp).1)]
    have h := model_lower A i hb'
    rw [hz, budget_eq] at h
    exact hmass.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
