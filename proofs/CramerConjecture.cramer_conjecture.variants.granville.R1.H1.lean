import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_granville_R1
import Mathlib

-- Step CramerConjecture.cramer_conjecture.variants.granville.R1.H1: hypothesis H1 of reduction CramerConjecture.cramer_conjecture.variants.granville.R1
-- Credit: @deepqntm
-- H1 := let z (t : ℝ) := (Finset.range (Nat.floor t + 1)).filter     (fun q => q.Prime ∧ (∏ p ∈ (Finset.Icc 2 q).filter Nat.Prime, (1 - 1 / (p : ℝ)))⁻¹ ≤ Real.log t)     |>.sup id   let E (x y k : ℕ) : ℝ := ∑ S ∈ (Finset.Icc 1 y).powersetCard k,     ∫ t in (x : ℝ)..(2 * (x : ℝ)),       ∏ p ∈ (Finset.Icc 2 (z t)).filter Nat.Prime, (1 - ((S.image (fun j => j % p)).card : ℝ) / p)   ∀ c : ℝ, 0 < c → c < 2 * Real.exp (-Real.eulerMascheroniConstant) →     ∃ (d : ℝ) (D : ℕ), 0 < d ∧ 0 < D ∧ ∀ N : ℕ, ∃ x y K : ℕ,       N ≤ x ∧ 3 ≤ x ∧ y = Nat.ceil (c * (Real.log (2 * (x : ℝ))) ^ 2) ∧       K = 2 * Nat.ceil ((D : ℝ) * (y : ℝ) / Real.log (x : ℝ)) + 1 ∧       (x : ℝ) ^ d < ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * E x y k

section GDevMertens

section
/- Reuses the existing open-math-agents #12357 proof of the identical Mertens product
input. The statements differ only by the parent reduction namespace. -/

-- Port of the PrimeNumberTheoremAnd project contributors,
-- AlexKontorovich/PrimeNumberTheoremAnd at 55270df80721, Apache-2.0.
-- Mertens contributions include Terence Tao, A. J. Irving, Giuseppe Sorge,
-- Robby Sneiderman and Yan Yablonovskiy. The comparison uses the reciprocal product.
-- The last step inverts the standard prime product to match the target.
-- Credit: marcusbuffett

section
open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

end

section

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
    log (riemannZeta (s:ℂ)).re = ∑' n, Λ n / (n^s * log n) := log_riemannZeta_eq hs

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

theorem sum_mangoldt_div_log_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) = log (log x) + eulerMascheroniConstant + E₂Λ x := by
    grind [γ.eq_eulerMascheroni]

lemma HasSum_log_one_sub_one_div_prime {p : ℕ} (hp : p.Prime) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) / (( n + 1) * p ^ (n + 1))) (log (1 - 1 / p)) := by
  convert! Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 / p) _|>.neg using 1
  · ext
    rw [div_pow, one_pow, div_div]
    ring
  · ring
  · simp only [one_div, abs_inv, Nat.abs_cast]
    exact inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt)

noncomputable abbrev M_eq_f (n : ℕ) :=
    if ¬n.Prime then Λ n /(n * log n) else 0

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

lemma M_eq_f.summable : Summable M_eq_f := by
  refine (vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 ≤ log (n : ℝ) := (le_log_iff_exp_le (by linarith : 0 < (n : ℝ))).2
    (exp_one_lt_three.le.trans hn')
  by_cases hp : n.Prime
  · simp [M_eq_f, hp]
  · simp only [M_eq_f, hp, not_false_eq_true, if_true, if_false]
    have hΛ : vonMangoldt.residueClass (0 : ZMod 1) n = Λ n := by
      simp [vonMangoldt.residueClass, Set.indicator, Subsingleton.elim (n : ZMod 1) 0]
    rw [hΛ, ← div_div, Real.norm_of_nonneg (by positivity)]
    exact div_le_self (by positivity) hl

lemma tsum_M_eq_f_eq_tsum :
    -∑' (n : ℕ), M_eq_f n = ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers M_eq_f.summable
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

private lemma partial_zero_floor {f : ℕ → ℝ} (hf : Summable f) (h0 : f 0=0) :
    Tendsto (fun x : ℝ => ∑ n ∈ Ioc 0 ⌊x⌋₊, f n) atTop (𝓝 (∑' n, f n)) := by
  have h := hf.hasSum.tendsto_sum_nat.comp ((tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α:=ℝ)))
  apply h.congr
  intro x
  change ∑ n ∈ range (⌊x⌋₊+1), f n = _
  rw [Nat.range_succ_eq_Icc_zero, ←add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), h0, zero_add]

lemma qualitative_product_error (hf : Summable M_eq_f)
    (cancel : -(∑' n : ℕ, M_eq_f n)=∑' p : ℕ, M_eq_summand p) :
    Tendsto E₃ atTop (𝓝 0) := by
  have hs := partial_zero_floor M_eq_summable (by simp [M_eq_summand])
  have hn := partial_zero_floor hf (by simp [M_eq_f])
  have herr : Tendsto E₂Λ atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp E₂Λ.bound'
  have both := (hs.add hn).sub herr
  rw [←cancel, neg_add_cancel, sub_zero] at both
  apply both.congr
  intro x
  have split (n : ℕ) : M_eq_summand n + M_eq_f n =
      (if n.Prime then log (1-1/(n:ℝ)) else 0) + Λ n / (n*log n) := by
    by_cases prime : n.Prime
    · simp only [M_eq_summand,M_eq_f,prime,not_true_eq_false,↓reduceIte,add_zero,
        vonMangoldt_apply_prime prime]
      have ne : log n ≠ 0 := by simp; grind [prime.two_le]
      field_simp
    · simp [M_eq_summand,M_eq_f,prime]
  change (∑ p ∈ Ioc 0 ⌊x⌋₊, M_eq_summand p) + (∑ p ∈ Ioc 0 ⌊x⌋₊, M_eq_f p) - E₂Λ x = _
  rw [←sum_add_distrib]
  simp_rw [split]
  rw [sum_add_distrib, sum_mangoldt_div_log_eq, E₃, sum_filter]
  ring

theorem E₃.bound'' : (fun x ↦ ∏ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1 - (1:ℝ) / p)) ~[atTop] (fun x ↦ exp (-eulerMascheroniConstant) / log x) := by
   rw [isEquivalent_iff_tendsto_one]
   · convert Tendsto.congr' ?_ (Tendsto.rexp (qualitative_product_error M_eq_f.summable tsum_M_eq_f_eq_tsum)) using 2 with x
     · simp
     simp only [Filter.EventuallyEq, Pi.div_apply, eventually_atTop]; use 2; intro x hx
     rw [prod_one_minus_div_prime_eq (by linarith)]
     have : 0 < log x := by apply log_pos; linarith
     field_simp
   simp only [ne_eq, div_eq_zero_iff, exp_ne_zero, log_eq_zero, eventually_atTop]; use 2
   grind

end Mertens
end
end

end GDevMertens

section GDevSieve

open scoped Classical

namespace OMALib.Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem log_le_log_floor_add (x : ℝ) (hx : 1 ≤ x) :
    Real.log ⌊x⌋₊ ≤ Real.log x ∧ Real.log x ≤ Real.log ⌊x⌋₊ + Real.log 2 := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
  have hN : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  constructor
  · exact Real.log_le_log (by linarith) hle
  · rw [← Real.log_mul (by linarith) (by norm_num)]
    apply Real.log_le_log (by linarith)
    linarith

/-- **Mertens' first theorem.** For real `x ≥ 1`,
`|∑_{p ≤ x} log p / p - log x| ≤ log 4 + log 2 + 1 + primePowerConst`. -/
theorem abs_sum_log_div_sub_log_le (x : ℝ) (hx : 1 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ mertens1Const + Real.log 2 := by
  have h := abs_sum_log_div_sub_log_le_nat ⌊x⌋₊
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x hx
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' first theorem**, existential form. -/
theorem mertens1 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ C :=
  ⟨mertens1Const + Real.log 2, fun x hx => abs_sum_log_div_sub_log_le x (by linarith)⟩

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N with ha_def
  set b := Real.log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring

theorem abs_mertensG_sub_le (N : ℕ) (hN : 2 ≤ N) :
    |mertensG N - mertensG 2| ≤ (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := mertensG_step n hn
    calc |mertensG (n + 1) - mertensG 2|
        = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG 2)| := by ring_nf
      _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG 2| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring


/-- The constant in Mertens' second theorem over the naturals. -/
noncomputable def mertens2NatConst : ℝ :=
  |mertensG 2| + (2 * mertens1Const + 1) / Real.log 2

theorem mertens1Const_nonneg : 0 ≤ mertens1Const := by
  have := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold mertens1Const; linarith

/-- **Mertens' second theorem** over the naturals: for `N ≥ 2`,
`|∑_{p ≤ N} 1 / p - log log N| ≤ mertens2NatConst`. -/
theorem abs_sum_inv_sub_log_log_le_nat (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N)| ≤ mertens2NatConst := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hlN0 : 0 < Real.log N := by linarith
  have hG := abs_mertensG_sub_le N hN
  have hR := abs_sum_log_div_sub_log_le_nat N
  have hC := mertens1Const_nonneg
  have e : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N) =
      mertensG 2 + (mertensG N - mertensG 2) +
        ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N := by
    rw [show mertensG 2 + (mertensG N - mertensG 2) = mertensG N by ring]
    unfold mertensG; ring
  rw [e]
  have h1 : |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| ≤
      mertens1Const / Real.log 2 := by
    rw [abs_div, abs_of_pos hlN0]
    calc _ ≤ mertens1Const / Real.log N := div_le_div_of_nonneg_right hR hlN0.le
      _ ≤ mertens1Const / Real.log 2 := div_le_div_of_nonneg_left hC hl2 hlN
  have h2 : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
      (mertens1Const + 1) / Real.log 2 := by
    have : 0 ≤ 1 / Real.log N := by positivity
    have : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
        (mertens1Const + 1) * (1 / Real.log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    rw [div_eq_mul_one_div (mertens1Const + 1)]
    exact this
  have h3 : mertens2NatConst =
      |mertensG 2| + (mertens1Const + 1) / Real.log 2 + mertens1Const / Real.log 2 := by
    unfold mertens2NatConst; ring
  rw [h3]
  calc _ ≤ |mertensG 2 + (mertensG N - mertensG 2)| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := abs_add_le _ _
    _ ≤ |mertensG 2| + |mertensG N - mertensG 2| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

theorem log_log_floor_le (x : ℝ) (hx : 2 ≤ x) :
    Real.log (Real.log ⌊x⌋₊) ≤ Real.log (Real.log x) ∧
      Real.log (Real.log x) ≤ Real.log (Real.log ⌊x⌋₊) + 1 := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hN2r : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN2
  have hlN : Real.log 2 ≤ Real.log ⌊x⌋₊ := Real.log_le_log (by norm_num) hN2r
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN0 : 0 < Real.log ⌊x⌋₊ := by linarith
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x (by linarith)
  have hlx : 0 < Real.log x := by linarith
  constructor
  · exact Real.log_le_log hlN0 h1
  · have hq := Real.log_le_sub_one_of_pos (div_pos hlx hlN0)
    rw [Real.log_div hlx.ne' hlN0.ne'] at hq
    have : Real.log x / Real.log ⌊x⌋₊ - 1 ≤ 1 := by
      rw [div_sub_one hlN0.ne', div_le_iff₀ hlN0]; linarith
    linarith

/-- The constant in Mertens' second theorem over the reals. -/
noncomputable def mertens2Const : ℝ := mertens2NatConst + 1

/-- **Mertens' second theorem.** For real `x ≥ 2`,
`|∑_{p ≤ x} 1 / p - log log x| ≤ mertens2Const`. -/
theorem abs_sum_inv_sub_log_log_le (x : ℝ) (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ mertens2Const := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h := abs_sum_inv_sub_log_log_le_nat ⌊x⌋₊ hN2
  obtain ⟨h1, h2⟩ := log_log_floor_le x hx
  unfold mertens2Const
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' second theorem**, existential form. -/
theorem mertens2 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ C :=
  ⟨mertens2Const, abs_sum_inv_sub_log_log_le⟩

theorem log_one_sub_inv_bounds {p : ℕ} (hp : p.Prime) :
    -(1 / (p : ℝ)) - Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 ≤
        Real.log (1 - 1 / (p : ℝ)) ∧
      Real.log (1 - 1 / (p : ℝ)) ≤ -(1 / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hpos
    have e : 1 - (1 - 1 / (p : ℝ))⁻¹ = -(1 / (p : ℝ)) - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [e] at h
    have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
    have : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 := by
      rw [div_div, div_le_div_iff₀ hden (by positivity)]
      nlinarith
    linarith
  · have h := Real.log_le_sub_one_of_pos hpos
    linarith

/-- **Mertens' third theorem**, explicit form. For real `z ≥ 2`,
`exp (-c) / log z ≤ ∏_{p ≤ z} (1 - 1 / p) ≤ exp (mertens2Const) / log z`
with `c = mertens2Const + primePowerConst / log 2`. -/
theorem prod_one_sub_inv_bounds (z : ℝ) (hz : 2 ≤ z) :
    Real.exp (-(mertens2Const + primePowerConst / Real.log 2)) / Real.log z ≤
        ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≤ Real.exp mertens2Const / Real.log z := by
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hne : ∀ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≠ 0 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    intro h; linarith
  have hPpos : 0 < ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hlogP := Real.log_prod (s := Nat.primesLE ⌊z⌋₊) (f := fun p => (1 - 1 / (p : ℝ))) hne
  have hup : Real.log (∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ))) ≤
      -∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 : ℝ) / p := by
    rw [hlogP, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun p hp => (log_one_sub_inv_bounds (Nat.mem_primesLE.mp hp).2).2
  have hlo : -∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 : ℝ) / p - primePowerConst / Real.log 2 ≤
      Real.log (∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ))) := by
    rw [hlogP]
    have hK := sum_log_div_mul_sub_one_le (Nat.primesLE ⌊z⌋₊)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK' : ∑ p ∈ Nat.primesLE ⌊z⌋₊, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 ≤
        primePowerConst / Real.log 2 := by
      rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hK hl2.le
    have hs := Finset.sum_le_sum (s := Nat.primesLE ⌊z⌋₊) fun p hp =>
      (log_one_sub_inv_bounds (Nat.mem_primesLE.mp hp).2).1
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hs
    linarith
  have hM := abs_sum_inv_sub_log_log_le z hz
  rw [abs_le] at hM
  have hexp : ∀ t : ℝ, Real.exp t / Real.log z = Real.exp (t - Real.log (Real.log z)) := by
    intro t
    rw [Real.exp_sub, Real.exp_log hlz]
  rw [hexp, hexp, ← Real.exp_log hPpos]
  constructor
  · apply Real.exp_le_exp.mpr; linarith [hM.1, hM.2]
  · apply Real.exp_le_exp.mpr; linarith [hM.1, hM.2]

/-- **Mertens' third theorem**, existential form: there are constants `0 < c₁` and `c₂` with
`c₁ / log z ≤ ∏_{p ≤ z} (1 - 1 / p) ≤ c₂ / log z` for all real `z ≥ 2`. -/
theorem mertens3 : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z : ℝ, 2 ≤ z →
    c₁ / Real.log z ≤ ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≤ c₂ / Real.log z :=
  ⟨_, _, Real.exp_pos _, Real.exp_pos _, prod_one_sub_inv_bounds⟩


end OMALib.Mertens


open scoped Classical
open Finset

namespace OMALib.Sieve

variable {ι : Type*} [DecidableEq ι]

/-- The Selberg function `h(p) = g(p)/(1 - g(p))` attached to a local density `g`. -/
noncomputable def hFun (g : ι → ℝ) (p : ι) : ℝ := g p / (1 - g p)

/-- Selberg's normaliser `G = Σ_{S ∈ D} Π_{p ∈ S} h(p)` for a support family `D`. -/
noncomputable def selbergG (g : ι → ℝ) (D : Finset (Finset ι)) : ℝ :=
  ∑ S ∈ D, ∏ p ∈ S, hFun g p

/-- The optimal Selberg weights
`λ_S = (-1)^{|S|} (Π_{p∈S} g(p)⁻¹) G⁻¹ Σ_{T ∈ D, S ⊆ T} Π_{p∈T} h(p)`. -/
noncomputable def selbergWeight (g : ι → ℝ) (D : Finset (Finset ι)) (S : Finset ι) : ℝ :=
  (-1) ^ S.card * (∏ p ∈ S, (g p)⁻¹) / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p

/-- Inclusion-exclusion over an interval `[U, T]` of the subset lattice. -/
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0 := by
  have h1 : ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card
      = ∑ V ∈ (T \ U).powerset, (-1 : ℝ) ^ U.card * (-1) ^ V.card := by
    refine Finset.sum_nbij' (fun S => S \ U) (fun V => U ∪ V) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro V hV
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hV ⊢
      refine ⟨union_subset hUT (hV.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      exact union_sdiff_of_subset hS.2
    · intro V hV
      simp only [mem_powerset, mem_coe] at hV
      have : Disjoint U V := by
        rw [disjoint_iff_ne]; intro a ha b hb hab; subst hab
        have := hV hb; simp at this; exact this.2 ha
      exact union_sdiff_cancel_left this
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hS.2]
  have h2 : ∑ V ∈ (T \ U).powerset, ((-1 : ℝ)) ^ V.card = if T \ U = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := T \ U))
    push_cast at this
    rw [this]
  rw [h1, ← mul_sum, h2]
  have : T \ U = ∅ ↔ T = U := by
    constructor
    · intro h; exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hUT
    · intro h; subst h; simp
  by_cases hT : T = U
  · simp [hT]
  · rw [if_neg (by rwa [this]), if_neg hT, mul_zero]

section Abstract

variable {Q : Finset ι} {g : ι → ℝ} {D : Finset (Finset ι)}

theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p := div_pos (hg0 p hp) (by linarith [hg1 p hp])

theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p :=
  prod_pos fun p hp => hFun_pos hg0 hg1 (hS hp)

/-- `G ≥ 1`, since the empty set contributes `1`. -/
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D := by
  unfold selbergG
  have := single_le_sum (f := fun S => ∏ p ∈ S, hFun g p)
    (fun S hS => (prod_hFun_pos hg0 hg1 (hDQ S hS)).le) hemp
  simpa using this

theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p := by
  unfold selbergWeight
  have h : (∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => inv_mul_cancel₀ (hg0 p (hS hp)).ne'
  calc _ = (-1) ^ S.card / selbergG g D * (∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p) *
        ((∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p) := by ring
    _ = _ := by rw [h, mul_one]

/-- The diagonalising variables `y_U = Σ_{S ∈ D, U ⊆ S} λ_S g(S)` of the Selberg weights. -/
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0 := by
  set G := selbergG g D
  set hS : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have e1 : ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = ∑ S ∈ D, ∑ T ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun S hSD => ?_
    by_cases hU : U ⊆ S
    · rw [if_pos hU, selbergWeight_mul_prod hg0 (hDQ S hSD), mul_sum, sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : S ⊆ T <;> simp [hU, hST, hS, G]
    · rw [if_neg hU]; symm
      exact sum_eq_zero fun T _ => by simp [hU]
  rw [e1, sum_comm]
  have e2 : ∀ T ∈ D, (∑ S ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0)
      = if T = U then (-1) ^ U.card / G * hS U else 0 := by
    intro T hT
    rw [← sum_filter]
    by_cases hUT : U ⊆ T
    · have hf : D.filter (fun S => U ⊆ S ∧ S ⊆ T) = T.powerset.filter (fun S => U ⊆ S) := by
        ext S; simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hdown T hT S h2, h1, h2⟩
      rw [hf, ← sum_mul, ← sum_div, sum_interval_neg_one_pow hUT]
      by_cases hTU : T = U
      · subst hTU; simp
      · simp [hTU]
    · have hTU : T ≠ U := by rintro rfl; exact hUT le_rfl
      rw [if_neg hTU]
      refine sum_eq_zero fun S hS' => ?_
      simp only [mem_filter] at hS'
      exact absurd (hS'.2.1.trans hS'.2.2) hUT
  rw [sum_congr rfl e2, sum_ite_eq']
  split_ifs <;> ring

theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0 := by
  have hinv : (∏ p ∈ S₁ ∩ S₂, g p)⁻¹ = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← prod_inv_distrib]
    have : ∀ p ∈ S₁ ∩ S₂, (g p)⁻¹ = 1 + (hFun g p)⁻¹ := by
      intro p hp
      have hp' : p ∈ Q := h₁ (mem_inter.mp hp).1
      have a := hg0 p hp'; have b := hg1 p hp'
      unfold hFun; rw [inv_div]; field_simp; ring
    rw [prod_congr rfl this, prod_one_add]
    exact sum_congr rfl fun U _ => by rw [prod_inv_distrib]
  have hsum : ∑ U ∈ Q.powerset, (if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0)
      = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext U; simp only [mem_filter, mem_powerset, subset_inter_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1.trans h₁, h⟩
  have hne : (∏ p ∈ S₁ ∩ S₂, g p) ≠ 0 :=
    (prod_pos fun p hp => hg0 p (h₁ (mem_inter.mp hp).1)).ne'
  rw [hsum, ← hinv, ← prod_union_inter (s₁ := S₁) (s₂ := S₂)]
  field_simp

/-- The Selberg quadratic form evaluated at the optimal weights equals `1 / G`. -/
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D := by
  set G := selbergG g D with hG
  set a : Finset ι → ℝ := fun S => selbergWeight g D S * ∏ p ∈ S, g p
  set w : Finset ι → ℝ := fun U => (∏ p ∈ U, hFun g p)⁻¹
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have e1 : ∀ S₁ ∈ D, ∀ S₂ ∈ D,
      selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
        = ∑ U ∈ Q.powerset, w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0)) := by
    intro S₁ h₁ S₂ h₂
    rw [prod_union_eq hg0 hg1 (hDQ _ h₁) (hDQ _ h₂), mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases u1 : U ⊆ S₁ <;> by_cases u2 : U ⊆ S₂ <;> simp [u1, u2, a, w] <;> ring
  rw [sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => e1 S₁ h₁ S₂ h₂]
  have eswap : ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∑ U ∈ Q.powerset,
      w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0))
      = ∑ U ∈ Q.powerset, w U * ((∑ S ∈ D with U ⊆ S, a S) * (∑ S ∈ D with U ⊆ S, a S)) := by
    simp_rw [sum_filter, sum_mul_sum, mul_sum]
    conv_lhs => arg 2; ext S₁; rw [sum_comm]
    rw [sum_comm]
  rw [eswap]
  have hy : ∀ U, ∑ S ∈ D with U ⊆ S, a S
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0 :=
    selbergY hg0 hDQ hdown
  simp_rw [hy]
  have e3 : ∀ U ∈ Q.powerset, w U * ((if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0) *
      (if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0))
      = if U ∈ D then (∏ p ∈ U, hFun g p) / G ^ 2 else 0 := by
    intro U hU
    split_ifs with hUD
    · have hpos := prod_hFun_pos hg0 hg1 (hDQ U hUD)
      simp only [w]
      field_simp
      rw [← pow_mul, mul_comm (U.card) 2, pow_mul]; simp
    · simp
  rw [sum_congr rfl e3, ← sum_filter]
  have : Q.powerset.filter (fun U => U ∈ D) = D := by
    ext U; simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hDQ U h, h⟩⟩
  rw [this, ← sum_div]
  change G / G ^ 2 = 1 / G
  field_simp

/-- The optimal Selberg weights satisfy `|λ_S| ≤ 1`. -/
theorem abs_selbergWeight_le (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1 := by
  set G := selbergG g D with hG
  set hp : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have hSQ := hDQ S hS
  have hnn : ∀ T ⊆ Q, 0 ≤ hp T := fun T hT => (prod_hFun_pos hg0 hg1 hT).le
  have hginv : 0 < ∏ p ∈ S, (g p)⁻¹ := prod_pos fun p h => inv_pos.mpr (hg0 p (hSQ h))
  have habs : |selbergWeight g D S|
      = (∏ p ∈ S, (g p)⁻¹) * (∑ T ∈ D with S ⊆ T, hp T) / G := by
    unfold selbergWeight
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hginv, abs_of_pos (by linarith : (0:ℝ) < G),
      abs_of_nonneg (sum_nonneg fun T hT => hnn T (hDQ T (mem_filter.mp hT).1))]
    ring
  rw [habs, div_le_one (by linarith)]
  have key : ∀ T ∈ D.filter (fun T => S ⊆ T),
      (∏ p ∈ S, (g p)⁻¹) * hp T = ∑ W ∈ S.powerset, hp (W ∪ (T \ S)) := by
    intro T hT
    have hST := (mem_filter.mp hT).2
    have h1 : hp T = hp S * hp (T \ S) := by
      simp only [hp]; rw [mul_comm, prod_sdiff hST]
    have h2 : (∏ p ∈ S, (g p)⁻¹) * hp S = ∏ p ∈ S, (1 + hFun g p) := by
      simp only [hp]; rw [← prod_mul_distrib]
      refine prod_congr rfl fun p h => ?_
      have a := hg0 p (hSQ h); have b := hg1 p (hSQ h)
      have c : 1 - g p ≠ 0 := by linarith
      unfold hFun; field_simp; ring
    rw [h1, ← mul_assoc, h2, prod_one_add, sum_mul]
    refine sum_congr rfl fun W hW => ?_
    simp only [hp]
    rw [prod_union]
    exact disjoint_of_subset_left (mem_powerset.mp hW) disjoint_sdiff
  rw [mul_sum, sum_congr rfl key, sum_comm, ← sum_product']
  rw [← sum_image (s := S.powerset ×ˢ D.filter (fun T => S ⊆ T)) (g := fun x => x.1 ∪ (x.2 \ S))
    (f := hp)]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro U hU
      simp only [mem_image, mem_product, mem_powerset, mem_filter] at hU
      obtain ⟨⟨W, T⟩, ⟨hW, hT, _⟩, rfl⟩ := hU
      exact hdown T hT _ (union_subset (hW.trans (by assumption)) sdiff_subset)
    · intro U hU _
      exact hnn U (hDQ U hU)
  · intro x hx y hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset, mem_filter] at hx hy
    simp only at hxy
    have e1 : x.1 = (x.1 ∪ (x.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hx.1]
    have e2 : y.1 = (y.1 ∪ (y.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hy.1]
    have f1 : x.2 = S ∪ (x.1 ∪ (x.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hx.1, union_sdiff_of_subset hx.2.2]
    have f2 : y.2 = S ∪ (y.1 ∪ (y.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hy.1, union_sdiff_of_subset hy.2.2]
    exact Prod.ext (by rw [e1, e2, hxy]) (by rw [f1, f2, hxy])

theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1 := by
  have hG1 : 1 ≤ selbergG g D := one_le_selbergG hg0 hg1 hDQ hemp
  unfold selbergWeight
  simp only [card_empty, pow_zero, prod_empty, one_mul, empty_subset, filter_true_of_mem,
    implies_true]
  change 1 / selbergG g D * selbergG g D = 1
  field_simp

/-- **Selberg's upper-bound sieve, abstract form.**

`A` is a finite family of objects, `E a` is the set of primes dividing `a`, `Q` is the finite
set of sieving primes, and `D` is any down-closed family of subsets of `Q` containing `∅` (the
support of the Selberg weights; for the classical sieve, the sets of primes with product `< z`).
If for every `S ⊆ Q` the number of `a` divisible by all of `S` is `X * Π_{p∈S} g p + r S`, with
`0 < g p < 1`, then the number of `a` free of all primes of `Q` is at most
`X / G + Σ_{S₁, S₂ ∈ D} |r (S₁ ∪ S₂)|`, where `G = selbergG g D`. -/
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
  set lam := selbergWeight g D
  have step1 : ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2 := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun a _ => ?_
    split_ifs with hd
    · have : (∑ S ∈ D, if S ⊆ E a then lam S else 0) = lam ∅ := by
        have e := sum_ite_eq' D ∅ lam
        rw [if_pos hemp] at e
        rw [← e]
        refine sum_congr rfl fun S hS => ?_
        by_cases hS0 : S = ∅
        · subst hS0; simp
        · have : ¬ S ⊆ E a := by
            intro h
            apply hS0
            exact subset_empty.mp fun x hx =>
              (disjoint_left.mp hd (hDQ S hS hx) (h hx)).elim
          simp [this, hS0, Ne.symm hS0]
      have e1 : lam ∅ = 1 := selbergWeight_empty hg0 hg1 hDQ hemp
      rw [this, e1]; norm_num
    · positivity
  have step2 : ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2
      = ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ) := by
    simp_rw [sq, sum_mul_sum, card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun S₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : S₁ ⊆ E a <;> by_cases h2 : S₂ ⊆ E a <;> simp [h1, h2, union_subset_iff]
  have step3 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ)
      = X * (∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * ∏ p ∈ S₁ ∪ S₂, g p)
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₁ h₁ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₂ h₂ => ?_
    rw [hr _ (union_subset (hDQ _ h₁) (hDQ _ h₂))]; ring
  have step4 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂)
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have a1 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₁
    have a2 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₂
    calc lam S₁ * lam S₂ * r (S₁ ∪ S₂) ≤ |lam S₁ * lam S₂ * r (S₁ ∪ S₂)| := le_abs_self _
      _ = |lam S₁| * |lam S₂| * |r (S₁ ∪ S₂)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * |r (S₁ ∪ S₂)| := by gcongr
      _ = _ := by ring
  rw [selberg_mainTerm hg0 hg1 hDQ hdown hemp] at step3
  calc _ ≤ _ := step1
    _ = _ := step2
    _ = _ := step3
    _ ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
      rw [mul_one_div]; linarith

end Abstract

/- ## Counting residue conditions -/


theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hfun : (fun k => P (m * q + k)) = P := by
      funext k; apply propext
      rw [hper (m * q + k), hper k, Nat.mul_add_mod]
    rw [Nat.mul_succ, Nat.count_add, ih]
    have : Nat.count (fun k => P (m * q + k)) m = Nat.count P m := by
      simp_rw [hfun]
    rw [this]; ring

/-- Counting a periodic set in an initial segment: if `P` is `m`-periodic with `K` solutions
in `[0, m)`, then the number of solutions in `[0, N)` is `N K / m` up to an error of at most `K`. -/
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card := by
  rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
  set K := Nat.count P m
  have hN : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hc : Nat.count P N = (N / m) * K + Nat.count P (N % m) := by
    conv_lhs => rw [hN]
    rw [Nat.count_add, count_periodic_mul P hper]
    congr 1
    congr 1
    funext k; apply propext
    rw [hper (m * (N / m) + k), hper k, Nat.mul_add_mod]
  have hle : Nat.count P (N % m) ≤ K := Nat.count_monotone P (Nat.mod_lt N hm).le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt N hm
  have hNR : (N : ℝ) = m * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) := by exact_mod_cast hN
  rw [hc, abs_le]
  push_cast
  have hleR : ((Nat.count P (N % m) : ℕ) : ℝ) ≤ K := by exact_mod_cast hle
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have e : (N : ℝ) * K / m = ((N / m : ℕ) : ℝ) * K + ((N % m : ℕ) : ℝ) * K / m := by
    rw [hNR]; field_simp
  have h2 : ((N % m : ℕ) : ℝ) * K / m ≤ K := by
    rw [div_le_iff₀ hmR]; nlinarith
  have h3 : 0 ≤ ((N % m : ℕ) : ℝ) * K / m := by positivity
  rw [e]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.count P (N % m))]


theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card := by
  have : ((range (p * m)).filter F).card
      = ((range p ×ˢ range m).filter (fun x => F (x.1 + p * x.2))).card := by
    refine Finset.card_nbij' (fun r => (r % p, r / p)) (fun x => x.1 + p * x.2) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_setOf_eq, mem_product] at hr ⊢
      refine ⟨⟨Nat.mod_lt _ hp, ?_⟩, by rw [Nat.mod_add_div]; exact hr.2⟩
      exact Nat.div_lt_of_lt_mul hr.1
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_setOf_eq, mem_product] at hx ⊢
      refine ⟨?_, hx.2⟩
      calc x.1 + p * x.2 < p + p * x.2 := by omega
        _ = p * (x.2 + 1) := by ring
        _ ≤ p * m := Nat.mul_le_mul_left _ hx.1.2
    · intro r _
      simp only [Nat.mod_add_div]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_setOf_eq, mem_product] at hx
      simp only
      refine Prod.ext ?_ ?_
      · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
      · simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx.1.1, zero_add]
  rw [this, card_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card := by
  set f : ℕ → ℕ := fun t => (j + p * t) % m
  have hinj : Set.InjOn f (range m) := by
    intro t ht t' ht' h
    simp only [coe_range, Set.mem_Iio] at ht ht'
    have h1 : j + p * t ≡ j + p * t' [MOD m] := h
    have h2 := Nat.ModEq.add_left_cancel' j h1
    have h3 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hpm) h2
    have := Nat.mod_eq_of_lt ht; have := Nat.mod_eq_of_lt ht'
    unfold Nat.ModEq at h3; omega
  have himg : (range m).image f = range m := by
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_image, mem_range] at hu ⊢
      obtain ⟨t, _, rfl⟩ := hu
      exact Nat.mod_lt _ hm
    · rw [card_image_of_injOn hinj]
  have hfilt : (range m).filter (fun t => P (j + p * t)) = (range m).filter (fun t => P (f t)) := by
    refine filter_congr fun t _ => ?_
    simp only [f]; exact hper _
  have himg2 : (range m).filter P = ((range m).filter (fun t => P (f t))).image f := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hu, hP⟩
      rw [← himg] at hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      exact ⟨t, ⟨ht, hP⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hP⟩, rfl⟩
      exact ⟨mem_range.mpr (Nat.mod_lt _ hm), hP⟩
  rw [hfilt, himg2, card_image_of_injOn (hinj.mono (filter_subset _ _))]

/-- Chinese remainder count: if each condition `C p` is `p`-periodic, the number of residues
modulo `Π_{p∈S} p` satisfying all of them is `Π_{p∈S} ω(p)`. -/
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hm : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (hS' q hq).pos
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hS' q hq)).mpr (fun h => hpS (h ▸ hq))
    rw [prod_insert hpS, prod_insert hpS, card_filter_range_mul (fun r => ∀ q ∈ insert p S, C q r) hp.pos, ← ih hS']
    have hperS : ∀ n, (∀ q ∈ S, C q n) ↔ (∀ q ∈ S, C q (n % ∏ q ∈ S, q)) := by
      intro n
      refine forall₂_congr fun q hq => ?_
      have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
      rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
    have step : ∀ j ∈ range p,
        ((range (∏ q ∈ S, q)).filter (fun t => ∀ q ∈ insert p S, C q (j + p * t))).card
          = if C p j then ((range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, C q r)).card else 0 := by
      intro j hj
      have hj' : ∀ t, C p (j + p * t) ↔ C p j := by
        intro t
        rw [hper p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      simp_rw [forall_mem_insert, hj']
      split_ifs with hc
      · simp only [hc, true_and]
        convert card_filter_range_shift (fun n => ∀ q ∈ S, C q n) hm hcop hperS j using 2 <;> (ext; simp)
      · simp [hc]
    rw [sum_congr rfl step, ← sum_filter, sum_const, smul_eq_mul]

/- ## Selberg's sieve for residue conditions -/

/-- The number `ω(p)` of residues `r ∈ [0, p)` that are removed by the local condition `C p`. -/
noncomputable def omega (C : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((range p).filter (C p)).card

/-- The classical Selberg support: sets of primes from `Q` whose product is `< z`. -/
noncomputable def levelFamily (Q : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => ∏ p ∈ S, p < z)

/-- The number of `n < N` meeting every condition `C p`, `p ∈ S`, is `N Π_{p∈S} ω(p)/p` up to an
error of at most `Π_{p∈S} ω(p)`. -/
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hS p hp).pos
  have hper' : ∀ n, (∀ p ∈ S, C p n) ↔ (∀ p ∈ S, C p (n % ∏ q ∈ S, q)) := by
    intro n
    refine forall₂_congr fun q hq => ?_
    have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
    rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
  have hcount := card_filter_range_periodic (fun n => ∀ p ∈ S, C p n) hm hper' N
  have hK := card_filter_range_prod C hper S hS
  have hK' : (((range (∏ p ∈ S, p)).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
      = ∏ p ∈ S, (omega C p : ℝ) := by
    have e : ∏ i ∈ S, omega C i = ∏ p ∈ S, ((range p).filter (C p)).card := rfl
    rw [← Nat.cast_prod, e, ← hK]
  rw [hK'] at hcount
  convert hcount using 3
  rw [prod_div_distrib]; push_cast; ring

/-- **Selberg's sieve for residue conditions.** For each prime `p ∈ Q` let `C p` be a
`p`-periodic condition on `ℕ` holding for `ω(p)` residues, with `0 < ω(p) < p`. Then the number
of `n < N` satisfying no condition `C p`, `p ∈ Q`, is at most
`N / G + Σ_{S₁,S₂ ∈ D} Π_{p ∈ S₁ ∪ S₂} ω(p)`, with `G = selbergG (ω/p) D`, for any down-closed
support family `D ∋ ∅` of subsets of `Q`. -/
theorem selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
  set g : ℕ → ℝ := fun p => (omega C p : ℝ) / p
  have hg0 : ∀ p ∈ Q, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast hω0 p hp) (by exact_mod_cast (hQ p hp).pos)
  have hg1 : ∀ p ∈ Q, g p < 1 := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast (hQ p hp).pos
    simp only [g]; rw [div_lt_one this]; exact_mod_cast hω1 p hp
  set E : ℕ → Finset ℕ := fun n => Q.filter (fun p => C p n)
  set r : Finset ℕ → ℝ := fun S =>
    (((range N).filter (fun n => S ⊆ E n)).card : ℝ) - N * ∏ p ∈ S, g p
  have key := selberg_sieve_abstract (range N) E hg0 hg1 hDQ hdown hemp (N : ℝ) r
    (fun S _ => by simp only [r]; rw [add_sub_cancel])
  have hrem : ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset (hDQ _ h₁) (hDQ _ h₂)
    have hc : ((range N).filter (fun n => S₁ ∪ S₂ ⊆ E n)).card
        = ((range N).filter (fun n => ∀ p ∈ S₁ ∪ S₂, C p n)).card := by
      congr 1; ext n
      simp only [E, mem_filter, subset_iff]
      exact ⟨fun h => ⟨h.1, fun p hp => (h.2 hp).2⟩, fun h => ⟨h.1, fun p hp => ⟨hSQ hp, h.2 p hp⟩⟩⟩
    have := card_residue_error C hper (S₁ ∪ S₂) (fun p hp => hQ p (hSQ hp)) N
    simp only [r]; rw [hc]
    exact this
  have k2 := key.trans (add_le_add le_rfl hrem)
  have hc : ((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card
      = ((range N).filter (fun n => Disjoint Q (E n))).card := by
    congr 1; ext n
    simp only [E, disjoint_left, mem_filter, not_and]
    exact ⟨fun h => ⟨h.1, fun p hp _ => h.2 p hp⟩, fun h => ⟨h.1, fun p hp => h.2 hp hp⟩⟩
  have hc' : (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      = (((range N).filter (fun n => Disjoint Q (E n))).card : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  exact k2

theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q :=
  fun S hS => mem_powerset.mp (mem_filter.mp hS).1

theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z := by
  intro S hS T hT
  simp only [levelFamily, mem_filter, mem_powerset] at hS ⊢
  refine ⟨hT.trans hS.1, lt_of_le_of_lt ?_ hS.2⟩
  exact prod_le_prod_of_subset_of_one_le' hT fun p hp _ => (hQ p (hS.1 hp)).one_lt.le

theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ levelFamily Q z := by
  simp only [levelFamily, mem_filter, empty_mem_powerset, prod_empty, true_and]; omega

theorem card_levelFamily_le {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (z : ℕ) :
    (levelFamily Q z).card ≤ z := by
  have := card_le_card_of_injOn (s := levelFamily Q z) (t := range z) (fun S => ∏ p ∈ S, p)
    (fun S hS => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_setOf_eq] at hS
      simp only [coe_range, Set.mem_Iio]; exact hS.2)
    (fun S hS T hT h => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_setOf_eq] at hS hT
      have h1 := Nat.primeFactors_prod (s := S) fun p hp => hQ p (hS.1 hp)
      have h2 := Nat.primeFactors_prod (s := T) fun p hp => hQ p (hT.1 hp)
      simp only at h
      rw [← h1, ← h2, h])
  simpa using this

/-- **Selberg's sieve at level `z`, with a crude explicit remainder.** With the classical support
`levelFamily Q z` (products of primes `< z`), the number of `n < N` meeting no condition `C p`,
`p ∈ Q`, is at most `N / G + z ^ 4`. -/
theorem selberg_residue_level (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 4 := by
  have key := selberg_residue N Q hQ C hper hω0 hω1 (levelFamily Q z) levelFamily_subset
    (levelFamily_down hQ) (empty_mem_levelFamily hz)
  refine key.trans (add_le_add le_rfl ?_)
  have hterm : ∀ S₁ ∈ levelFamily Q z, ∀ S₂ ∈ levelFamily Q z,
      ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ (z : ℝ) ^ 2 := by
    intro S₁ h₁ S₂ h₂
    have h₁' := h₁; have h₂' := h₂
    simp only [levelFamily, mem_filter, mem_powerset] at h₁' h₂'
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset h₁'.1 h₂'.1
    have a : ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ ∏ p ∈ S₁ ∪ S₂, (p : ℝ) :=
      prod_le_prod (fun p _ => by positivity)
        (fun p hp => by exact_mod_cast (hω1 p (hSQ hp)).le)
    have b : ∏ p ∈ S₁ ∪ S₂, p ≤ (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := by
      rw [← prod_union_inter]
      exact Nat.le_mul_of_pos_right _ (prod_pos fun p hp => (hQ p (h₁'.1 (mem_inter.mp hp).1)).pos)
    have c : (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ≤ z * z :=
      Nat.mul_le_mul h₁'.2.le h₂'.2.le
    have : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast b.trans c
    push_cast at this
    linarith
  calc ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ)
      ≤ ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, (z : ℝ) ^ 2 :=
        sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => hterm S₁ h₁ S₂ h₂
    _ = ((levelFamily Q z).card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        have h1 : ((levelFamily Q z).card : ℝ) ≤ z := by exact_mod_cast card_levelFamily_le hQ z
        have h0 : (0 : ℝ) ≤ ((levelFamily Q z).card : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by positivity)
    _ = (z : ℝ) ^ 4 := by ring

/-- `selbergG` only depends on `g` on the primes of `Q`. -/
theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : selbergG g D = selbergG g' D := by
  unfold selbergG hFun
  exact sum_congr rfl fun S hS => prod_congr rfl fun p hp => by rw [h p (hDQ S hS hp)]


end OMALib.Sieve

end GDevSieve

section GDevProb

open Finset

namespace GranvilleH1

noncomputable def Om (P : Finset ℕ) : Finset (P → ℕ) := Fintype.piFinset fun p : P => range p.1

def surv (P U : Finset ℕ) (a : P → ℕ) : Finset ℕ := U.filter fun j => ∀ p : P, j % p.1 ≠ a p

noncomputable def Qf (P S : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - ((S.image fun j => j % p).card : ℝ) / p)

theorem mem_Om {P : Finset ℕ} {a : P → ℕ} : a ∈ Om P ↔ ∀ p : P, a p < p.1 := by
  simp [Om, Fintype.mem_piFinset]

theorem card_Om (P : Finset ℕ) : (Om P).card = ∏ p ∈ P, p := by
  rw [Om, Fintype.card_piFinset]
  simp only [card_range]
  exact prod_coe_sort P (fun p => p)

theorem card_Om_pos {P : Finset ℕ} (hP : ∀ p ∈ P, 0 < p) : 0 < (Om P).card := by
  rw [card_Om]
  exact prod_pos hP

theorem image_mod_subset (S : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    (S.image fun j => j % p) ⊆ range p := by
  intro r hr
  simp only [mem_image] at hr
  obtain ⟨j, -, rfl⟩ := hr
  exact mem_range.mpr (Nat.mod_lt _ hp)

theorem card_image_mod_le (S : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    (S.image fun j => j % p).card ≤ p := by
  simpa using card_le_card (image_mod_subset S hp)

theorem count_avoid (P S : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) :
    ((Om P).filter fun a => ∀ j ∈ S, ∀ p : P, j % p.1 ≠ a p).card
      = ∏ p ∈ P, (p - (S.image fun j => j % p).card) := by
  have hset : ((Om P).filter fun a => ∀ j ∈ S, ∀ p : P, j % p.1 ≠ a p)
      = Fintype.piFinset fun p : P => range p.1 \ S.image fun j => j % p.1 := by
    ext a
    simp only [mem_filter, mem_Om, Fintype.mem_piFinset, mem_sdiff, mem_range, mem_image,
      not_exists, not_and]
    constructor
    · rintro ⟨h1, h2⟩ p
      exact ⟨h1 p, fun j hj => h2 j hj p⟩
    · intro h
      exact ⟨fun p => (h p).1, fun j hj p => (h p).2 j hj⟩
  rw [hset, Fintype.card_piFinset]
  have : ∀ p : P, (range p.1 \ S.image fun j => j % p.1).card
      = p.1 - (S.image fun j => j % p.1).card := by
    intro p
    rw [card_sdiff_of_subset (image_mod_subset S (hP p.1 p.2)), card_range]
  simp_rw [this]
  exact prod_coe_sort P (fun p => p - (S.image fun j => j % p).card)

theorem Qf_mul_prod (P S : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) :
    Qf P S * ∏ p ∈ P, (p : ℝ)
      = (((Om P).filter fun a => ∀ j ∈ S, ∀ p : P, j % p.1 ≠ a p).card : ℝ) := by
  rw [count_avoid P S hP, Qf, ← prod_mul_distrib, Nat.cast_prod]
  refine prod_congr rfl fun p hp => ?_
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hP p hp).ne'
  rw [Nat.cast_sub (card_image_mod_le S (hP p hp))]
  field_simp

theorem Qf_nonneg (P S : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) : 0 ≤ Qf P S := by
  unfold Qf
  refine prod_nonneg fun p hp => ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hP p hp
  rw [sub_nonneg, div_le_one hp0]
  exact_mod_cast card_image_mod_le S (hP p hp)

theorem Qf_le_one (P S : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) : Qf P S ≤ 1 := by
  unfold Qf
  refine prod_le_one (fun p hp => ?_) fun p hp => ?_
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast hP p hp
    rw [sub_nonneg, div_le_one hp0]
    exact_mod_cast card_image_mod_le S (hP p hp)
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast hP p hp
    have : 0 ≤ ((S.image fun j => j % p).card : ℝ) / p := by positivity
    linarith

theorem powersetCard_filter_subset {U A : Finset ℕ} (hA : A ⊆ U) (k : ℕ) :
    (powersetCard k U).filter (fun S => S ⊆ A) = powersetCard k A := by
  ext S
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨-, hk⟩, hSA⟩
    exact ⟨hSA, hk⟩
  · rintro ⟨hSA, hk⟩
    exact ⟨⟨hSA.trans hA, hk⟩, hSA⟩

theorem sum_Qf_identity (P U : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) (k : ℕ) :
    (∑ S ∈ powersetCard k U, Qf P S) * ∏ p ∈ P, (p : ℝ)
      = ∑ a ∈ Om P, (((surv P U a).card.choose k : ℕ) : ℝ) := by
  rw [sum_mul]
  have h1 : ∀ S ∈ powersetCard k U, Qf P S * ∏ p ∈ P, (p : ℝ)
      = ∑ a ∈ Om P, if S ⊆ surv P U a then (1 : ℝ) else 0 := by
    intro S hS
    rw [Qf_mul_prod P S hP, sum_boole]
    have hSU : S ⊆ U := (mem_powersetCard.mp hS).1
    have hfc : ((Om P).filter fun a => ∀ j ∈ S, ∀ p : P, j % p.1 ≠ a p)
        = (Om P).filter fun a => S ⊆ surv P U a := by
      refine filter_congr fun a _ => ?_
      constructor
      · intro h j hj
        simp only [surv, mem_filter]
        exact ⟨hSU hj, h j hj⟩
      · intro h j hj
        have := h hj
        simp only [surv, mem_filter] at this
        exact this.2
    rw [hfc]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_boole, powersetCard_filter_subset (show surv P U a ⊆ U from filter_subset _ U) k,
    card_powersetCard]

theorem alt_choose_ge (K X : ℕ) (hK : Odd K) :
    (if X = 0 then (1 : ℝ) else 0) - (X.choose K : ℝ)
      ≤ ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * (X.choose k : ℝ) := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · have hK1 : 1 ≤ K := hK.pos
    rw [sum_range_succ']
    simp only [if_true, Nat.choose_zero_succ, Nat.cast_zero, mul_zero, sum_const_zero,
      zero_add, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
    rw [Nat.choose_eq_zero_of_lt hK1]
    simp
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hX)
    have heq :
        (∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ((b + 1).choose k : ℝ)) =
          (-1 : ℝ) ^ K * (b.choose K : ℝ) := by
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := b) (m := K))
    rw [Nat.succ_eq_add_one, heq, hK.neg_one_pow]
    simp only [Nat.add_one_ne_zero, if_false, zero_sub, neg_one_mul, neg_le_neg_iff]
    exact_mod_cast Nat.choose_le_choose K (Nat.le_succ b)

theorem F_lower (P U : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) (K : ℕ) (hK : Odd K) :
    (((Om P).filter fun a => surv P U a = ∅).card : ℝ) / ∏ p ∈ P, (p : ℝ)
        - ∑ S ∈ powersetCard K U, Qf P S
      ≤ ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ∑ S ∈ powersetCard k U, Qf P S := by
  have hN : (0 : ℝ) < ∏ p ∈ P, (p : ℝ) := prod_pos fun p hp => by exact_mod_cast hP p hp
  have key : (∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ∑ S ∈ powersetCard k U, Qf P S)
      * ∏ p ∈ P, (p : ℝ)
      = ∑ a ∈ Om P, ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ((surv P U a).card.choose k : ℝ) := by
    rw [sum_mul]
    simp_rw [mul_assoc, sum_Qf_identity P U hP, mul_sum]
    rw [sum_comm]
  have key2 : ((((Om P).filter fun a => surv P U a = ∅).card : ℝ) / ∏ p ∈ P, (p : ℝ)
        - ∑ S ∈ powersetCard K U, Qf P S) * ∏ p ∈ P, (p : ℝ)
      = ∑ a ∈ Om P, ((if (surv P U a).card = 0 then (1 : ℝ) else 0)
          - ((surv P U a).card.choose K : ℝ)) := by
    rw [sub_mul, div_mul_cancel₀ _ hN.ne', sum_Qf_identity P U hP, sum_sub_distrib]
    congr 1
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun a _ => ?_
    simp [card_eq_zero]
  have hle := mul_le_mul_of_nonneg_right (le_refl (1 : ℝ)) hN.le
  refine le_of_mul_le_mul_right ?_ hN
  rw [key, key2]
  exact sum_le_sum fun a _ => alt_choose_ge K _ hK

abbrev cov (L : Finset ℕ) (c : L → ℕ) (j : ℕ) : Prop := ∃ p : L, j % p.1 = c p

noncomputable def gL (L : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ s ∈ range (m + 1), (-1 : ℝ) ^ s * (m.choose s : ℝ) * ∏ p ∈ L, (1 - (s : ℝ) / p)

theorem image_mod_card_of_lt {S : Finset ℕ} {p : ℕ} (h : ∀ j ∈ S, j < p) :
    (S.image fun j => j % p).card = S.card := by
  refine card_image_of_injOn fun i hi j hj hij => ?_
  rwa [Nat.mod_eq_of_lt (h i hi), Nat.mod_eq_of_lt (h j hj)] at hij

theorem cov_count (L J : Finset ℕ) (y : ℕ) (hL : ∀ p ∈ L, y < p) (hJ : ∀ j ∈ J, j ≤ y) :
    (((Om L).filter fun c => ∀ j ∈ J, cov L c j).card : ℝ) = (∏ p ∈ L, (p : ℝ)) * gL L J.card := by
  classical
  have hL0 : ∀ p ∈ L, 0 < p := fun p hp => lt_of_le_of_lt (Nat.zero_le y) (hL p hp)
  have hind : ∀ c ∈ Om L, (if (∀ j ∈ J, cov L c j) then (1 : ℝ) else 0)
      = ∑ S ∈ J.powerset, (-1 : ℝ) ^ S.card * if (∀ j ∈ S, ∀ p : L, j % p.1 ≠ c p) then 1 else 0 := by
    intro c _
    have h1 : (∀ j ∈ J, cov L c j) ↔ J.filter (fun j => ¬ cov L c j) = ∅ := by
      rw [filter_eq_empty_iff]
      simp
    have h2 := (sum_powerset_neg_one_pow_card (x := J.filter (fun j => ¬ cov L c j)))
    have h2' : (∑ m ∈ (J.filter (fun j => ¬ cov L c j)).powerset, (-1 : ℝ) ^ m.card)
        = if J.filter (fun j => ¬ cov L c j) = ∅ then 1 else 0 := by
      exact_mod_cast h2
    rw [if_congr h1 rfl rfl, ← h2']
    rw [← sum_filter_add_sum_filter_not J.powerset (fun S => S ⊆ J.filter (fun j => ¬ cov L c j))]
    have h3 : J.powerset.filter (fun S => S ⊆ J.filter (fun j => ¬ cov L c j))
        = (J.filter (fun j => ¬ cov L c j)).powerset := by
      ext S
      simp only [mem_filter, mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans (filter_subset _ _), h⟩⟩
    rw [h3]
    have h4 : ∑ x ∈ J.powerset.filter (fun S => ¬ S ⊆ J.filter (fun j => ¬ cov L c j)),
        (-1 : ℝ) ^ x.card * (if (∀ j ∈ x, ∀ p : L, j % p.1 ≠ c p) then 1 else 0) = 0 := by
      refine sum_eq_zero fun S hS => ?_
      simp only [mem_filter, mem_powerset] at hS
      have : ¬ (∀ j ∈ S, ∀ p : L, j % p.1 ≠ c p) := by
        intro h
        apply hS.2
        intro j hj
        simp only [mem_filter, cov, not_exists]
        exact ⟨hS.1 hj, h j hj⟩
      rw [if_neg this, mul_zero]
    rw [h4, add_zero]
    refine sum_congr rfl fun S hS => ?_
    have : ∀ j ∈ S, ∀ p : L, j % p.1 ≠ c p := by
      intro j hj
      have := mem_powerset.mp hS hj
      simp only [mem_filter, cov, not_exists] at this
      exact this.2
    rw [if_pos this, mul_one]
  rw [card_filter, Nat.cast_sum]
  push_cast
  rw [sum_congr rfl hind, sum_comm]
  have h5 : ∀ S ∈ J.powerset, ∑ c ∈ Om L, (-1 : ℝ) ^ S.card *
      (if (∀ j ∈ S, ∀ p : L, j % p.1 ≠ c p) then 1 else 0)
      = (-1 : ℝ) ^ S.card * ∏ p ∈ L, ((p : ℝ) - S.card) := by
    intro S hS
    rw [← mul_sum, sum_boole, count_avoid L S hL0, Nat.cast_prod]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    have hlt : ∀ j ∈ S, j < p := fun j hj => lt_of_le_of_lt (hJ j (mem_powerset.mp hS hj)) (hL p hp)
    rw [image_mod_card_of_lt hlt]
    have : S.card ≤ p := by
      have h6 : S.card ≤ (range p).card := by
        apply card_le_card
        intro j hj
        exact mem_range.mpr (hlt j hj)
      simpa using h6
    rw [Nat.cast_sub this]
  rw [sum_congr rfl h5]
  rw [sum_powerset_apply_card (fun m => (-1 : ℝ) ^ m * ∏ p ∈ L, ((p : ℝ) - m)), gL, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [nsmul_eq_mul]
  have : ∏ p ∈ L, ((p : ℝ) - s) = (∏ p ∈ L, (p : ℝ)) * ∏ p ∈ L, (1 - (s : ℝ) / p) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have : (p : ℝ) ≠ 0 := by exact_mod_cast (hL0 p hp).ne'
    field_simp
  rw [this]
  ring

theorem cov_mono (L : Finset ℕ) {J₁ J₂ : Finset ℕ} (h : J₁ ⊆ J₂) :
    ((Om L).filter fun c => ∀ j ∈ J₂, cov L c j).card
      ≤ ((Om L).filter fun c => ∀ j ∈ J₁, cov L c j).card := by
  apply card_le_card
  intro c hc
  simp only [mem_filter] at hc ⊢
  exact ⟨hc.1, fun j hj => hc.2 j (h hj)⟩

theorem gL_anti (L : Finset ℕ) (y : ℕ) (hL : ∀ p ∈ L, y < p) {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂)
    (h2 : m₂ ≤ y) : gL L m₂ ≤ gL L m₁ := by
  obtain ⟨U₂, -, hU₂, hc₂⟩ := exists_subsuperset_card_eq (s := (∅ : Finset ℕ))
    (t := Icc 1 y) (n := m₂) (empty_subset _) (by simp) (by simpa using h2)
  obtain ⟨U₁, -, hU₁, hc₁⟩ := exists_subsuperset_card_eq (s := (∅ : Finset ℕ))
    (t := U₂) (n := m₁) (empty_subset _) (by simp) (by rw [hc₂]; exact h12)
  have hJ₂ : ∀ j ∈ U₂, j ≤ y := fun j hj => (mem_Icc.mp (hU₂ hj)).2
  have hJ₁ : ∀ j ∈ U₁, j ≤ y := fun j hj => hJ₂ j (hU₁ hj)
  have hN : (0 : ℝ) < ∏ p ∈ L, (p : ℝ) :=
    prod_pos fun p hp => by exact_mod_cast lt_of_le_of_lt (Nat.zero_le y) (hL p hp)
  have e₂ := cov_count L U₂ y hL hJ₂
  have e₁ := cov_count L U₁ y hL hJ₁
  rw [hc₂] at e₂
  rw [hc₁] at e₁
  have hm := cov_mono L hU₁
  have hm' : (((Om L).filter fun c => ∀ j ∈ U₂, cov L c j).card : ℝ)
      ≤ (((Om L).filter fun c => ∀ j ∈ U₁, cov L c j).card : ℝ) := by exact_mod_cast hm
  rw [e₂, e₁] at hm'
  exact le_of_mul_le_mul_left hm' hN

def survJ (Md J : Finset ℕ) (b : Md → ℕ) : Finset ℕ := J.filter fun j => ∀ p : Md, j % p.1 ≠ b p

theorem sum_card_survJ (Md J : Finset ℕ) (hMd : ∀ p ∈ Md, 0 < p) :
    ∑ b ∈ Om Md, ((survJ Md J b).card : ℝ) = (J.card : ℝ) * ∏ p ∈ Md, ((p : ℝ) - 1) := by
  have h1 : ∀ b ∈ Om Md, ((survJ Md J b).card : ℝ)
      = ∑ j ∈ J, if (∀ p : Md, j % p.1 ≠ b p) then (1 : ℝ) else 0 := by
    intro b _
    rw [survJ, card_filter]
    push_cast
    rfl
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ j ∈ J, ∑ b ∈ Om Md, (if (∀ p : Md, j % p.1 ≠ b p) then (1 : ℝ) else 0)
      = ∏ p ∈ Md, ((p : ℝ) - 1) := by
    intro j _
    rw [sum_boole]
    have h3 : ((Om Md).filter fun b => ∀ p : Md, j % p.1 ≠ b p)
        = ((Om Md).filter fun b => ∀ i ∈ ({j} : Finset ℕ), ∀ p : Md, i % p.1 ≠ b p) := by
      simp
    rw [h3, count_avoid Md {j} hMd, Nat.cast_prod]
    refine prod_congr rfl fun p hp => ?_
    rw [image_singleton, card_singleton, Nat.cast_sub (hMd p hp), Nat.cast_one]
  rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]

theorem markov_survJ (Md J : Finset ℕ) (hMd : ∀ p ∈ Md, 0 < p) (m₀ : ℕ) :
    (((Om Md).filter fun b => m₀ < (survJ Md J b).card).card : ℝ) * ((m₀ : ℝ) + 1)
      ≤ (J.card : ℝ) * ∏ p ∈ Md, ((p : ℝ) - 1) := by
  rw [← sum_card_survJ Md J hMd, card_eq_sum_ones, Nat.cast_sum, sum_mul]
  calc ∑ b ∈ (Om Md).filter (fun b => m₀ < (survJ Md J b).card), ((1 : ℕ) : ℝ) * ((m₀ : ℝ) + 1)
      ≤ ∑ b ∈ (Om Md).filter (fun b => m₀ < (survJ Md J b).card), ((survJ Md J b).card : ℝ) := by
        refine sum_le_sum fun b hb => ?_
        simp only [mem_filter] at hb
        have : ((m₀ : ℝ) + 1) ≤ ((survJ Md J b).card : ℝ) := by exact_mod_cast hb.2
        simpa using this
    _ ≤ ∑ b ∈ Om Md, ((survJ Md J b).card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _

noncomputable def glue (P Md Lg : Finset ℕ) (b : Md → ℕ) (c : Lg → ℕ) : P → ℕ := fun p =>
  if h : p.1 ∈ Md then b ⟨p.1, h⟩ else if h' : p.1 ∈ Lg then c ⟨p.1, h'⟩ else 0

theorem main_count (P Md Lg U : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) (hMd : Md ⊆ P) (hLg : Lg ⊆ P)
    (hdisj : Disjoint Md Lg) :
    ∑ b ∈ Om Md, ((Om Lg).filter fun c =>
        ∀ j ∈ survJ Md (U.filter fun j => ∀ p ∈ P \ (Md ∪ Lg), j % p ≠ 0) b, cov Lg c j).card
      ≤ ((Om P).filter fun a => surv P U a = ∅).card := by
  classical
  set J := U.filter fun j => ∀ p ∈ P \ (Md ∪ Lg), j % p ≠ 0 with hJ
  set G := (Om Md ×ˢ Om Lg).filter (fun bc => ∀ j ∈ survJ Md J bc.1, cov Lg bc.2 j) with hG
  have hcardG : G.card = ∑ b ∈ Om Md, ((Om Lg).filter fun c =>
      ∀ j ∈ survJ Md J b, cov Lg c j).card := by
    rw [hG, card_filter, sum_product]
    refine sum_congr rfl fun b _ => ?_
    rw [card_filter]
  rw [← hcardG]
  refine card_le_card_of_injOn (fun bc => glue P Md Lg bc.1 bc.2) ?_ ?_
  · intro bc hbc
    simp only [hG, coe_filter, Set.mem_setOf_eq, mem_product] at hbc
    obtain ⟨⟨hb, hc⟩, hcov⟩ := hbc
    simp only [coe_filter, Set.mem_setOf_eq]
    refine ⟨?_, ?_⟩
    · rw [mem_Om]
      intro p
      unfold glue
      split_ifs with h1 h2
      · exact (mem_Om.mp hb) ⟨p.1, h1⟩
      · exact (mem_Om.mp hc) ⟨p.1, h2⟩
      · exact hP p.1 p.2
    · rw [eq_empty_iff_forall_notMem]
      intro j hj
      simp only [surv, mem_filter] at hj
      obtain ⟨hjU, hj⟩ := hj
      by_cases hs : ∃ p ∈ P \ (Md ∪ Lg), j % p = 0
      · obtain ⟨p, hp, hp0⟩ := hs
        have hpP : p ∈ P := (mem_sdiff.mp hp).1
        have hpM : p ∉ Md := fun h => (mem_sdiff.mp hp).2 (mem_union_left _ h)
        have hpL : p ∉ Lg := fun h => (mem_sdiff.mp hp).2 (mem_union_right _ h)
        apply hj ⟨p, hpP⟩
        simp [glue, hpM, hpL, hp0]
      · push_neg at hs
        by_cases hm : ∃ p : Md, j % p.1 = bc.1 p
        · obtain ⟨p, hp⟩ := hm
          apply hj ⟨p.1, hMd p.2⟩
          simp [glue, p.2, hp]
        · push_neg at hm
          have hjJ : j ∈ survJ Md J bc.1 := by
            simp only [survJ, hJ, mem_filter]
            exact ⟨⟨hjU, hs⟩, hm⟩
          obtain ⟨p, hp⟩ := hcov j hjJ
          have hpM : p.1 ∉ Md := fun h => disjoint_left.mp hdisj h p.2
          apply hj ⟨p.1, hLg p.2⟩
          simp [glue, hpM, p.2, hp]
  · intro bc₁ h₁ bc₂ h₂ heq
    simp only [hG, coe_filter, Set.mem_setOf_eq, mem_product] at h₁ h₂
    simp only at heq
    have hb : bc₁.1 = bc₂.1 := by
      funext p
      have := congrFun heq ⟨p.1, hMd p.2⟩
      simpa [glue, p.2] using this
    have hc : bc₁.2 = bc₂.2 := by
      funext p
      have hpM : p.1 ∉ Md := fun h => disjoint_left.mp hdisj h p.2
      have := congrFun heq ⟨p.1, hLg p.2⟩
      simpa [glue, hpM, p.2] using this
    exact Prod.ext hb hc

end GranvilleH1

end GDevProb

section GDevCoupon

open Finset Filter Topology

namespace GranvilleH1

noncomputable def cc (m h : ℕ) : ℝ :=
  ∑ s ∈ range (m + 1), (-1 : ℝ) ^ s * (m.choose s : ℝ) * (1 - (s : ℝ) / m) ^ h

theorem cc_zero_left (h : ℕ) : cc 0 h = 1 := by
  simp [cc]

theorem cc_succ_zero (m : ℕ) : cc (m + 1) 0 = 0 := by
  have h := Int.alternating_sum_range_choose (n := m + 1)
  have h' : (∑ s ∈ range (m + 1 + 1), (-1 : ℝ) ^ s * ((m + 1).choose s : ℝ)) = 0 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at this
    simpa using this
  simpa [cc] using h'

theorem one_sub_succ_div (m r : ℕ) (hr : r ∈ range (m + 1)) :
    (1 - ((r + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) = ((m : ℝ) / (m + 1)) * (1 - (r : ℝ) / m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : r = 0 := by simpa using hr
    subst this
    simp
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp
    ring

theorem cc_succ_succ (m h : ℕ) :
    cc (m + 1) (h + 1) = cc (m + 1) h + ((m : ℝ) / (m + 1)) ^ h * cc m h := by
  have key : cc (m + 1) h - cc (m + 1) (h + 1) = -(((m : ℝ) / (m + 1)) ^ h * cc m h) := by
    unfold cc
    rw [← sum_sub_distrib]
    have e1 : ∀ s ∈ range (m + 1 + 1),
        (-1 : ℝ) ^ s * ((m + 1).choose s : ℝ) * (1 - (s : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ h
          - (-1 : ℝ) ^ s * ((m + 1).choose s : ℝ) * (1 - (s : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (h + 1)
        = (-1 : ℝ) ^ s * ((m + 1).choose s : ℝ) * (1 - (s : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ h
          * ((s : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      intro s _
      ring
    rw [sum_congr rfl e1, sum_range_succ']
    simp only [Nat.cast_zero, zero_div, mul_zero, add_zero]
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun r hr => ?_
    have hc : ((m + 1).choose (r + 1) : ℝ) * (((r + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))
        = (m.choose r : ℝ) := by
      have h1 := Nat.add_one_mul_choose_eq m r
      have h2 : ((m + 1 : ℕ) : ℝ) * (m.choose r : ℝ) = ((m + 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
        exact_mod_cast h1
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [mul_div_assoc', div_eq_iff hm1, ← h2]
      ring
    rw [one_sub_succ_div m r hr, mul_pow, pow_succ]
    calc (-1 : ℝ) ^ r * -1 * ((m + 1).choose (r + 1) : ℝ) *
          (((m : ℝ) / (m + 1)) ^ h * (1 - (r : ℝ) / m) ^ h) * (((r + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))
        = -(((m : ℝ) / (m + 1)) ^ h * ((-1 : ℝ) ^ r * (((m + 1).choose (r + 1) : ℝ) *
          (((r + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) * (1 - (r : ℝ) / m) ^ h)) := by ring
      _ = _ := by rw [hc]
  linarith

theorem cc_nonneg_mono (m : ℕ) : ∀ h, 0 ≤ cc m h ∧ cc m h ≤ cc m (h + 1) := by
  induction m with
  | zero => intro h; simp [cc_zero_left]
  | succ m ih =>
    have hmono : ∀ h, cc (m + 1) h ≤ cc (m + 1) (h + 1) := by
      intro h
      rw [cc_succ_succ]
      have : 0 ≤ ((m : ℝ) / (m + 1)) ^ h * cc m h := mul_nonneg (by positivity) (ih h).1
      linarith
    have hnn : ∀ h, 0 ≤ cc (m + 1) h := by
      intro h
      induction h with
      | zero => rw [cc_succ_zero]
      | succ h ihh => exact ihh.trans (hmono h)
    exact fun h => ⟨hnn h, hmono h⟩

theorem cc_nonneg (m h : ℕ) : 0 ≤ cc m h := (cc_nonneg_mono m h).1

theorem cc_monotone (m : ℕ) : Monotone (cc m) :=
  monotone_nat_of_le_succ fun h => (cc_nonneg_mono m h).2

theorem cc_tendsto (m : ℕ) : Tendsto (cc m) atTop (𝓝 1) := by
  have hlim : ∀ s ∈ range (m + 1), Tendsto (fun h : ℕ => (-1 : ℝ) ^ s * (m.choose s : ℝ) *
      (1 - (s : ℝ) / m) ^ h) atTop (𝓝 (if s = 0 then 1 else 0)) := by
    intro s hs
    by_cases h0 : s = 0
    · subst h0
      simp
    · rw [if_neg h0]
      have hsm : s ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hs)
      have hm : 0 < m := lt_of_lt_of_le (Nat.pos_of_ne_zero h0) hsm
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      have hr0 : 0 ≤ 1 - (s : ℝ) / m := by
        rw [sub_nonneg, div_le_one hmR]
        exact_mod_cast hsm
      have hr1 : 1 - (s : ℝ) / m < 1 := by
        have : 0 < (s : ℝ) / m := div_pos (by exact_mod_cast Nat.pos_of_ne_zero h0) hmR
        linarith
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul ((-1 : ℝ) ^ s * (m.choose s : ℝ))
      simpa using this
  have := tendsto_finsetSum (range (m + 1)) hlim
  have hsum : ∑ s ∈ range (m + 1), (if s = 0 then (1 : ℝ) else 0) = 1 := by
    rw [sum_ite_eq' (range (m + 1)) 0 (fun _ => (1 : ℝ))]
    simp
  rw [hsum] at this
  exact this

theorem cc_le_one (m h : ℕ) : cc m h ≤ 1 :=
  (cc_monotone m).ge_of_tendsto (cc_tendsto m) h

theorem hasSum_exp_series (x : ℝ) : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem poisson_identity (m : ℕ) (hm : 0 < m) (lam : ℝ) :
    HasSum (fun h : ℕ => Real.exp (-lam) * (lam ^ h / (h.factorial : ℝ)) * cc m h)
      ((1 - Real.exp (-lam / m)) ^ m) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hterm : ∀ s ∈ range (m + 1), HasSum (fun h : ℕ => (-1 : ℝ) ^ s * (m.choose s : ℝ) *
      (Real.exp (-lam) * ((lam * (1 - (s : ℝ) / m)) ^ h / (h.factorial : ℝ))))
      ((-1 : ℝ) ^ s * (m.choose s : ℝ) * (Real.exp (-lam) * Real.exp (lam * (1 - (s : ℝ) / m)))) := by
    intro s _
    exact ((hasSum_exp_series _).mul_left (Real.exp (-lam))).mul_left _
  have h := hasSum_sum hterm
  have hfun : (fun h : ℕ => ∑ s ∈ range (m + 1), (-1 : ℝ) ^ s * (m.choose s : ℝ) *
      (Real.exp (-lam) * ((lam * (1 - (s : ℝ) / m)) ^ h / (h.factorial : ℝ))))
      = fun h : ℕ => Real.exp (-lam) * (lam ^ h / (h.factorial : ℝ)) * cc m h := by
    funext h
    rw [cc, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_pow]
    ring
  rw [hfun] at h
  convert h using 1
  rw [show (1 : ℝ) - Real.exp (-lam / m) = (-Real.exp (-lam / m)) + 1 by ring, add_pow]
  refine sum_congr rfl fun s _ => ?_
  rw [one_pow, mul_one, neg_pow, ← Real.exp_nat_mul, ← Real.exp_add]
  have : (s : ℝ) * (-lam / m) = -lam + lam * (1 - (s : ℝ) / m) := by
    field_simp
    ring
  rw [this]
  ring

theorem tsum_shift_le {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ n, 0 ≤ f n) (k : ℕ) :
    ∑' h, f (h + k) ≤ ∑' n, f n := by
  rw [← hf.sum_add_tsum_nat_add k]
  have : 0 ≤ ∑ i ∈ range k, f i := sum_nonneg fun i _ => hf0 i
  linarith

theorem poisson_tail (lam v : ℝ) (hlam : 0 ≤ lam) (hv : 1 ≤ v) (k : ℕ) :
    ∑' h, Real.exp (-lam) * (lam ^ (h + k) / ((h + k).factorial : ℝ))
      ≤ Real.exp (-lam) * Real.exp (lam * v) / v ^ k := by
  have hv0 : 0 < v := by linarith
  have hs : Summable fun n : ℕ => Real.exp (-lam) * ((lam * v) ^ n / (n.factorial : ℝ)) :=
    ((hasSum_exp_series (lam * v)).mul_left (Real.exp (-lam))).summable
  have hsum : HasSum (fun n : ℕ => Real.exp (-lam) * ((lam * v) ^ n / (n.factorial : ℝ)))
      (Real.exp (-lam) * Real.exp (lam * v)) := (hasSum_exp_series (lam * v)).mul_left _
  have hpt : ∀ h : ℕ, Real.exp (-lam) * (lam ^ (h + k) / ((h + k).factorial : ℝ))
      ≤ Real.exp (-lam) * ((lam * v) ^ (h + k) / ((h + k).factorial : ℝ)) / v ^ k := by
    intro h
    rw [le_div_iff₀ (pow_pos hv0 k), mul_pow]
    have hvk : v ^ k ≤ v ^ (h + k) := pow_le_pow_right₀ hv (Nat.le_add_left k h)
    have hA : 0 ≤ Real.exp (-lam) * (lam ^ (h + k) / ((h + k).factorial : ℝ)) := by positivity
    calc Real.exp (-lam) * (lam ^ (h + k) / ((h + k).factorial : ℝ)) * v ^ k
        ≤ Real.exp (-lam) * (lam ^ (h + k) / ((h + k).factorial : ℝ)) * v ^ (h + k) :=
          mul_le_mul_of_nonneg_left hvk hA
      _ = _ := by ring
  have hs1 : Summable fun h : ℕ => Real.exp (-lam) * (lam ^ (h + k) / ((h + k).factorial : ℝ)) := by
    have hs0 : Summable fun n : ℕ => Real.exp (-lam) * (lam ^ n / (n.factorial : ℝ)) :=
      ((hasSum_exp_series lam).mul_left (Real.exp (-lam))).summable
    exact (summable_nat_add_iff (f := fun n : ℕ => Real.exp (-lam) * (lam ^ n / (n.factorial : ℝ))) k).mpr hs0
  have hs3 : Summable fun h : ℕ => Real.exp (-lam) * ((lam * v) ^ (h + k) / ((h + k).factorial : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => Real.exp (-lam) * ((lam * v) ^ n / (n.factorial : ℝ))) k).mpr hs
  have hs2 : Summable fun h : ℕ => Real.exp (-lam) * ((lam * v) ^ (h + k) / ((h + k).factorial : ℝ)) / v ^ k :=
    hs3.div_const _
  calc ∑' h, Real.exp (-lam) * (lam ^ (h + k) / ((h + k).factorial : ℝ))
      ≤ ∑' h, Real.exp (-lam) * ((lam * v) ^ (h + k) / ((h + k).factorial : ℝ)) / v ^ k :=
        hs1.tsum_le_tsum hpt hs2
    _ = (∑' h, Real.exp (-lam) * ((lam * v) ^ (h + k) / ((h + k).factorial : ℝ))) / v ^ k :=
        tsum_div_const
    _ ≤ (Real.exp (-lam) * Real.exp (lam * v)) / v ^ k := by
        apply div_le_div_of_nonneg_right _ (pow_pos hv0 k).le
        rw [← hsum.tsum_eq]
        exact tsum_shift_le hs (fun n => by positivity) k

theorem cc_lower (m : ℕ) (hm : 0 < m) (lam v : ℝ) (hlam : 0 ≤ lam) (hv : 1 ≤ v) (h₀ : ℕ) :
    (1 - Real.exp (-lam / m)) ^ m - Real.exp (-lam) * Real.exp (lam * v) / v ^ (h₀ + 1)
      ≤ cc m h₀ := by
  have hP := poisson_identity m hm lam
  have hsP : Summable fun h : ℕ => Real.exp (-lam) * (lam ^ h / (h.factorial : ℝ)) * cc m h :=
    hP.summable
  have hsplit := hsP.sum_add_tsum_nat_add (h₀ + 1)
  rw [hP.tsum_eq] at hsplit
  have hpi : HasSum (fun h : ℕ => Real.exp (-lam) * (lam ^ h / (h.factorial : ℝ)))
      (Real.exp (-lam) * Real.exp lam) := (hasSum_exp_series lam).mul_left _
  have hpi1 : Real.exp (-lam) * Real.exp lam = 1 := by rw [← Real.exp_add]; simp
  have hA : ∑ i ∈ range (h₀ + 1), Real.exp (-lam) * (lam ^ i / (i.factorial : ℝ)) * cc m i ≤ cc m h₀ := by
    calc ∑ i ∈ range (h₀ + 1), Real.exp (-lam) * (lam ^ i / (i.factorial : ℝ)) * cc m i
        ≤ ∑ i ∈ range (h₀ + 1), Real.exp (-lam) * (lam ^ i / (i.factorial : ℝ)) * cc m h₀ := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact cc_monotone m (Nat.lt_succ_iff.mp (mem_range.mp hi))
      _ = (∑ i ∈ range (h₀ + 1), Real.exp (-lam) * (lam ^ i / (i.factorial : ℝ))) * cc m h₀ := by
          rw [sum_mul]
      _ ≤ 1 * cc m h₀ := by
          apply mul_le_mul_of_nonneg_right _ (cc_nonneg m h₀)
          rw [← hpi1]
          exact sum_le_hasSum _ (fun i _ => by positivity) hpi
      _ = cc m h₀ := one_mul _
  have hB : ∑' h, Real.exp (-lam) * (lam ^ (h + (h₀ + 1)) / ((h + (h₀ + 1)).factorial : ℝ)) * cc m (h + (h₀ + 1))
      ≤ Real.exp (-lam) * Real.exp (lam * v) / v ^ (h₀ + 1) := by
    refine le_trans ?_ (poisson_tail lam v hlam hv (h₀ + 1))
    have hs1 : Summable fun h : ℕ => Real.exp (-lam) * (lam ^ (h + (h₀ + 1)) / ((h + (h₀ + 1)).factorial : ℝ)) :=
      (summable_nat_add_iff (f := fun n : ℕ => Real.exp (-lam) * (lam ^ n / (n.factorial : ℝ))) (h₀ + 1)).mpr
        hpi.summable
    have hs2 : Summable fun h : ℕ => Real.exp (-lam) * (lam ^ (h + (h₀ + 1)) / ((h + (h₀ + 1)).factorial : ℝ)) * cc m (h + (h₀ + 1)) :=
      (summable_nat_add_iff (f := fun n : ℕ => Real.exp (-lam) * (lam ^ n / (n.factorial : ℝ)) * cc m n) (h₀ + 1)).mpr
        hsP
    refine hs2.tsum_le_tsum (fun h => ?_) hs1
    have h0 : 0 ≤ Real.exp (-lam) * (lam ^ (h + (h₀ + 1)) / ((h + (h₀ + 1)).factorial : ℝ)) := by positivity
    calc Real.exp (-lam) * (lam ^ (h + (h₀ + 1)) / ((h + (h₀ + 1)).factorial : ℝ)) * cc m (h + (h₀ + 1))
        ≤ Real.exp (-lam) * (lam ^ (h + (h₀ + 1)) / ((h + (h₀ + 1)).factorial : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (cc_le_one m _) h0
      _ = _ := mul_one _
  linarith

noncomputable def Wt (L : Finset ℕ) (m : ℕ) (B : Finset ℕ) : ℝ :=
  (∏ p ∈ B, ((m : ℝ) / p)) * ∏ p ∈ L \ B, (1 - (m : ℝ) / p)

theorem Wt_nonneg (L : Finset ℕ) (m : ℕ) (hL : ∀ p ∈ L, m ≤ p ∧ 0 < p) (B : Finset ℕ) (hB : B ⊆ L) :
    0 ≤ Wt L m B := by
  unfold Wt
  refine mul_nonneg (prod_nonneg fun p _ => by positivity) (prod_nonneg fun p hp => ?_)
  have hpL := (mem_sdiff.mp hp).1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (hL p hpL).2
  rw [sub_nonneg, div_le_one hp0]
  exact_mod_cast (hL p hpL).1

theorem prod_add_Wt (L : Finset ℕ) (m : ℕ) (u : ℝ) :
    ∏ p ∈ L, (((m : ℝ) / p) * u + (1 - (m : ℝ) / p)) = ∑ B ∈ L.powerset, Wt L m B * u ^ B.card := by
  rw [prod_add]
  refine sum_congr rfl fun B _ => ?_
  rw [Wt, prod_mul_distrib, prod_const]
  ring

theorem sum_Wt (L : Finset ℕ) (m : ℕ) : ∑ B ∈ L.powerset, Wt L m B = 1 := by
  have := prod_add_Wt L m 1
  simp only [mul_one, one_pow] at this
  rw [← this]
  refine prod_eq_one fun p _ => ?_
  ring

theorem gL_eq_sum_Wt (L : Finset ℕ) (m : ℕ) (hL : ∀ p ∈ L, 0 < p) :
    ∑ s ∈ range (m + 1), (-1 : ℝ) ^ s * (m.choose s : ℝ) * ∏ p ∈ L, (1 - (s : ℝ) / p)
      = ∑ B ∈ L.powerset, Wt L m B * cc m B.card := by
  have hfac : ∀ s ∈ range (m + 1), ∏ p ∈ L, (1 - (s : ℝ) / p)
      = ∑ B ∈ L.powerset, Wt L m B * (1 - (s : ℝ) / m) ^ B.card := by
    intro s hs
    rw [← prod_add_Wt]
    refine prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hL p hp).ne'
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : s = 0 := by simpa using hs
      subst this
      simp
    · have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp
      ring
  rw [sum_congr rfl fun s hs => by rw [hfac s hs]]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [cc, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  ring

theorem chernoff_lower_tail (L : Finset ℕ) (m : ℕ) (hL : ∀ p ∈ L, m ≤ p ∧ 0 < p) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (h₀ : ℕ) :
    ∑ B ∈ L.powerset.filter (fun B => B.card < h₀), Wt L m B
      ≤ (∏ p ∈ L, (((m : ℝ) / p) * u + (1 - (m : ℝ) / p))) / u ^ h₀ := by
  rw [prod_add_Wt, le_div_iff₀ (pow_pos hu0 h₀), sum_mul]
  calc ∑ B ∈ L.powerset.filter (fun B => B.card < h₀), Wt L m B * u ^ h₀
      ≤ ∑ B ∈ L.powerset.filter (fun B => B.card < h₀), Wt L m B * u ^ B.card := by
        refine sum_le_sum fun B hB => ?_
        simp only [mem_filter, mem_powerset] at hB
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu0.le hu1 hB.2.le)
          (Wt_nonneg L m hL B hB.1)
    _ ≤ ∑ B ∈ L.powerset, Wt L m B * u ^ B.card := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun B hB _ => ?_
        exact mul_nonneg (Wt_nonneg L m hL B (mem_powerset.mp hB)) (pow_nonneg hu0.le _)

theorem prod_le_exp (L : Finset ℕ) (m : ℕ) (hL : ∀ p ∈ L, m ≤ p ∧ 0 < p) (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    ∏ p ∈ L, (((m : ℝ) / p) * u + (1 - (m : ℝ) / p))
      ≤ Real.exp (-((1 - u) * m * ∑ p ∈ L, (1 : ℝ) / p)) := by
  rw [mul_sum, neg_eq_neg_one_mul, mul_sum, Real.exp_sum]
  refine prod_le_prod (fun p hp => ?_) fun p hp => ?_
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast (hL p hp).2
    have hmp : (m : ℝ) / p ≤ 1 := by
      rw [div_le_one hp0]; exact_mod_cast (hL p hp).1
    have : 0 ≤ (m : ℝ) / p := by positivity
    nlinarith
  · have e : ((m : ℝ) / p) * u + (1 - (m : ℝ) / p) = 1 - (1 - u) * m * (1 / (p : ℝ)) := by ring
    rw [e, show -1 * ((1 - u) * m * (1 / (p : ℝ))) = -((1 - u) * m * (1 / (p : ℝ))) by ring]
    exact Real.one_sub_le_exp_neg _

theorem gL_lower (L : Finset ℕ) (m : ℕ) (hL : ∀ p ∈ L, m ≤ p ∧ 0 < p) (h₀ : ℕ) :
    cc m h₀ * (1 - ∑ B ∈ L.powerset.filter (fun B => B.card < h₀), Wt L m B)
      ≤ ∑ s ∈ range (m + 1), (-1 : ℝ) ^ s * (m.choose s : ℝ) * ∏ p ∈ L, (1 - (s : ℝ) / p) := by
  rw [gL_eq_sum_Wt L m (fun p hp => (hL p hp).2)]
  have htot := sum_Wt L m
  rw [← sum_filter_add_sum_filter_not L.powerset (fun B => B.card < h₀)] at htot
  have hrest : ∑ B ∈ L.powerset.filter (fun B => ¬ B.card < h₀), Wt L m B
      = 1 - ∑ B ∈ L.powerset.filter (fun B => B.card < h₀), Wt L m B := by linarith
  rw [← hrest, ← sum_filter_add_sum_filter_not L.powerset (fun B => B.card < h₀), mul_sum]
  have h1 : 0 ≤ ∑ B ∈ L.powerset.filter (fun B => B.card < h₀), Wt L m B * cc m B.card := by
    refine sum_nonneg fun B hB => mul_nonneg ?_ (cc_nonneg _ _)
    exact Wt_nonneg L m hL B (mem_powerset.mp (mem_filter.mp hB).1)
  have h2 : ∑ B ∈ L.powerset.filter (fun B => ¬ B.card < h₀), cc m h₀ * Wt L m B
      ≤ ∑ B ∈ L.powerset.filter (fun B => ¬ B.card < h₀), Wt L m B * cc m B.card := by
    refine sum_le_sum fun B hB => ?_
    simp only [mem_filter, mem_powerset, not_lt] at hB
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (cc_monotone m hB.2) (Wt_nonneg L m hL B hB.1)
  linarith

end GranvilleH1

end GDevCoupon

section GDevAnalytic

open Finset Filter Topology

namespace GranvilleH1

noncomputable def PP (n : ℕ) : ℝ := ∏ p ∈ (Icc 2 n).filter Nat.Prime, (1 - 1 / (p : ℝ))

theorem PP_eq (n : ℕ) : PP n = ∏ p ∈ Ioc 0 n with p.Prime, (1 - (1 : ℝ) / p) := by
  unfold PP
  apply prod_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩
  · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨⟨hp.two_le, h2⟩, hp⟩

theorem PP_tendsto : Tendsto (fun n : ℕ => PP n /
    (Real.exp (-Real.eulerMascheroniConstant) / Real.log n)) atTop (𝓝 1) := by
  have h := Mertens.E₃.bound''
  have hv : ∀ᶠ x : ℝ in atTop, Real.exp (-Real.eulerMascheroniConstant) / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    have := Real.log_pos hx
    positivity
  have h2 := ((Asymptotics.isEquivalent_iff_tendsto_one hv).mp h).comp
    tendsto_natCast_atTop_atTop
  refine h2.congr (fun n => ?_)
  simp only [Function.comp, Pi.div_apply, Nat.floor_natCast, PP_eq]

theorem PP_bounds {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
    (1 - ε) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log n) ≤ PP n ∧
    PP n ≤ (1 + ε) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log n) := by
  have h := PP_tendsto
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨max N 2, fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hv : 0 < Real.exp (-Real.eulerMascheroniConstant) / Real.log n := by positivity
  rw [Real.dist_eq, abs_lt] at h1
  obtain ⟨h1a, h1b⟩ := h1
  have e := (div_mul_cancel₀ (PP n) hv.ne').symm
  constructor
  · rw [e]; apply mul_le_mul_of_nonneg_right _ hv.le; linarith
  · rw [e]; apply mul_le_mul_of_nonneg_right _ hv.le; linarith

theorem PP_nonneg (n : ℕ) : 0 ≤ PP n := by
  unfold PP
  apply prod_nonneg
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
  rw [sub_nonneg, div_le_one (by linarith)]
  linarith

theorem PP_pos (n : ℕ) : 0 < PP n := by
  unfold PP
  apply prod_pos
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

theorem PP_le_one (n : ℕ) : PP n ≤ 1 := by
  unfold PP
  apply prod_le_one
  · intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  · intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith

theorem primeCounting_le (n : ℕ) (hn : 2 ≤ n) :
    (Nat.primeCounting n : ℝ) ≤ 7 * n / Real.log n := by
  classical
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hAB := (card_filter_add_card_filter_not (s := Nat.primesLE n) (fun p => p * p ≤ n)).symm
  set A := (Nat.primesLE n).filter (fun p => p * p ≤ n)
  set B := (Nat.primesLE n).filter (fun p => ¬ p * p ≤ n)
  have hA : (A.card : ℝ) ≤ Real.sqrt n + 1 := by
    have hsub : A ⊆ range (Nat.sqrt n + 1) := by
      intro p hp
      simp only [A, mem_filter] at hp
      simp only [mem_range]
      exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr hp.2)
    have h1 := card_le_card hsub
    simp only [card_range] at h1
    have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast Nat.sqrt_le' n
    calc (A.card : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ Real.sqrt n + 1 := by push_cast; linarith
  have hB : (B.card : ℝ) * (Real.log n / 2) ≤ Real.log 4 * n := by
    have h1 : ∀ p ∈ B, Real.log n / 2 ≤ Real.log p := by
      intro p hp
      simp only [B, mem_filter, not_le, Nat.mem_primesLE] at hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.2.pos
      have h3 : (n : ℝ) < (p : ℝ) * p := by exact_mod_cast hp.2
      have h4 : Real.log n < Real.log ((p : ℝ) * p) := Real.log_lt_log (by positivity) h3
      rw [Real.log_mul hp0.ne' hp0.ne'] at h4
      linarith
    have h2 : ∑ p ∈ B, Real.log p ≤ ∑ p ∈ Nat.primesLE n, Real.log p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun p _ _ => Real.log_natCast_nonneg p)
    have h3 := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (by positivity)
    rw [Chebyshev.theta_eq_sum_primesLE_log] at h3
    have h4 : (B.card : ℝ) * (Real.log n / 2) ≤ ∑ p ∈ B, Real.log p := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum h1
    linarith
  have hB' : (B.card : ℝ) ≤ 2 * Real.log 4 * n / Real.log n := by
    rw [le_div_iff₀ hlog]; nlinarith
  have hsq' : Real.sqrt n + 1 ≤ 4 * n / Real.log n := by
    rw [le_div_iff₀ hlog]
    have hs := Real.sqrt_nonneg (n : ℝ)
    have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
    have hl : Real.log n ≤ 2 * Real.sqrt n - 2 := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < n))
      have h2 : Real.log (Real.sqrt n) = Real.log n / 2 := by
        rw [Real.log_sqrt (by positivity)]
      linarith
    nlinarith
  have hl4 : Real.log 4 < 3 / 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  rw [hAB]
  push_cast
  calc (A.card : ℝ) + B.card ≤ 4 * n / Real.log n + 2 * Real.log 4 * n / Real.log n :=
        add_le_add (hA.trans hsq') hB'
    _ ≤ 7 * n / Real.log n := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hlog.le
      nlinarith

theorem abel_primes (f : ℕ → ℝ) (M : ℕ) :
    ∑ p ∈ Nat.primesLE M, f p = (Nat.primeCounting M : ℝ) * f M +
      ∑ n ∈ range M, (Nat.primeCounting n : ℝ) * (f n - f (n + 1)) := by
  induction M with
  | zero => simp [Nat.primesLE_zero]
  | succ M ih =>
    have key : ∑ n ∈ range M, (Nat.primeCounting n : ℝ) * (f n - f (n + 1)) =
        ∑ p ∈ Nat.primesLE M, f p - (Nat.primeCounting M : ℝ) * f M := by linarith
    rw [sum_range_succ, key]
    simp only [← Nat.primesLE_card_eq_primeCounting]
    rw [Nat.primesLE_succ]
    split_ifs with h
    · rw [sum_insert (Nat.notMem_primesLE M), card_insert_of_notMem (Nat.notMem_primesLE M)]
      push_cast; ring
    · ring

theorem harmonic_Ico_ge (N M : ℕ) (hNM : N ≤ M) (hN : 1 ≤ N) :
    Real.log (M + 1) - (1 + Real.log N) ≤ ∑ n ∈ Ico N M, (1 : ℝ) / ((n : ℝ) + 1) := by
  have e : ∀ K : ℕ, ∑ n ∈ range K, (1 : ℝ) / ((n : ℝ) + 1) = (harmonic K : ℝ) := by
    intro K
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    apply sum_congr rfl
    intro i _
    push_cast
    rw [one_div]
  rw [sum_Ico_eq_sub _ hNM, e, e]
  have h1 := log_add_one_le_harmonic M
  have h2 := harmonic_le_one_add_log N
  push_cast at h1
  linarith

theorem pi_frequently {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (N : ℕ) :
    ∃ n, N ≤ n ∧ (Nat.primeCounting n : ℝ) ≤ (1 + ε) * n / Real.log n := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨C, hC⟩ := OMALib.Mertens.mertens1
  set f : ℕ → ℝ := fun n => Real.log n / n with hf
  set N₁ : ℕ := max N (⌈Real.exp (4 / ε)⌉₊ + 3) with hN₁
  have hN₁N : N ≤ N₁ := le_max_left _ _
  have hN₁3 : 3 ≤ N₁ := le_trans (by omega) (le_max_right N (⌈Real.exp (4 / ε)⌉₊ + 3))
  have hN₁e : Real.exp (4 / ε) ≤ (N₁ : ℝ) := by
    have h1 : (⌈Real.exp (4 / ε)⌉₊ + 3 : ℕ) ≤ N₁ := le_max_right _ _
    have h2 := Nat.le_ceil (Real.exp (4 / ε))
    have : ((⌈Real.exp (4 / ε)⌉₊ + 3 : ℕ) : ℝ) ≤ N₁ := by exact_mod_cast h1
    push_cast at this; linarith
  have hlogn : ∀ n : ℕ, N₁ ≤ n → 4 / ε ≤ Real.log n := by
    intro n hn
    have h1 : Real.exp (4 / ε) ≤ (n : ℝ) := by
      have : (N₁ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    calc 4 / ε = Real.log (Real.exp (4 / ε)) := (Real.log_exp _).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos _) h1
  have hfanti : ∀ n : ℕ, 3 ≤ n → f (n + 1) ≤ f n := by
    intro n hn
    have h3 : Real.exp 1 ≤ (n : ℝ) := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have := Real.exp_one_lt_d9
      linarith
    have h4 : Real.exp 1 ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Real.log_div_self_antitoneOn (Set.mem_Ici.mpr h3) (Set.mem_Ici.mpr h4)
      (by push_cast; linarith)
    simpa [hf] using this
  have hkey : ∀ n : ℕ, N₁ ≤ n →
      (1 + ε / 2) / ((n : ℝ) + 1) ≤ (Nat.primeCounting n : ℝ) * (f n - f (n + 1)) := by
    intro n hn
    have hpi := hcon n (hN₁N.trans hn)
    have hn3 : 3 ≤ n := hN₁3.trans hn
    have hd := hfanti n hn3
    have hl := hlogn n hn
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hlpos : 0 < Real.log n := lt_of_lt_of_le (by positivity) hl
    have hstep : (1 - ε / 4) / ((n : ℝ) + 1) ≤ (n / Real.log n) * (f n - f (n + 1)) := by
      simp only [hf]
      push_cast
      have hlog1 : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
        rw [← Real.log_div (by positivity) (by positivity)]
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
        rw [show ((n : ℝ) + 1) / n - 1 = 1 / n by field_simp; ring] at this
        exact this
      rw [div_le_iff₀ (by positivity)]
      have e : (n / Real.log n) * (Real.log n / n - Real.log (n + 1) / (n + 1)) * ((n : ℝ) + 1)
          = (n : ℝ) + 1 - n * Real.log (n + 1) / Real.log n := by
        field_simp
      rw [e]
      have h5 : (n : ℝ) * Real.log (n + 1) / Real.log n ≤ n + ε / 4 := by
        rw [div_le_iff₀ hlpos]
        have h1 : (n : ℝ) * (Real.log (n + 1) - Real.log n) ≤ 1 := by
          calc (n : ℝ) * (Real.log (n + 1) - Real.log n) ≤ n * (1 / n) :=
                mul_le_mul_of_nonneg_left hlog1 (by positivity)
            _ = 1 := by field_simp
        have h2 : 1 ≤ ε / 4 * Real.log n := by
          have := mul_le_mul_of_nonneg_left hl (show 0 ≤ ε / 4 by positivity)
          rw [show ε / 4 * (4 / ε) = 1 by field_simp] at this
          exact this
        nlinarith
      linarith
    have hfd : 0 ≤ f n - f (n + 1) := by linarith
    have h6 : (1 + ε) * (n / Real.log n) * (f n - f (n + 1)) ≤
        (Nat.primeCounting n : ℝ) * (f n - f (n + 1)) := by
      apply mul_le_mul_of_nonneg_right _ hfd
      rw [mul_div_assoc] at hpi
      linarith
    have h3 : (1 + ε / 2) / ((n : ℝ) + 1) ≤ (1 + ε) * ((1 - ε / 4) / ((n : ℝ) + 1)) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
      nlinarith
    calc (1 + ε / 2) / ((n : ℝ) + 1) ≤ (1 + ε) * ((1 - ε / 4) / ((n : ℝ) + 1)) := h3
      _ ≤ (1 + ε) * ((n / Real.log n) * (f n - f (n + 1))) :=
          mul_le_mul_of_nonneg_left hstep (by linarith)
      _ = (1 + ε) * (n / Real.log n) * (f n - f (n + 1)) := by ring
      _ ≤ _ := h6
  have hlower : ∀ M : ℕ, N₁ ≤ M →
      -((N₁ : ℝ) + 1) + (1 + ε / 2) * (Real.log M - (1 + Real.log N₁)) ≤
        ∑ p ∈ Nat.primesLE M, f p := by
    intro M hM
    have hA := abel_primes f M
    have hB := abel_primes f N₁
    rw [← sum_range_add_sum_Ico _ hM] at hA
    have hS : 0 ≤ ∑ p ∈ Nat.primesLE N₁, f p := by
      apply sum_nonneg
      intro p _
      simp only [hf]
      exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    have hpiN : (Nat.primeCounting N₁ : ℝ) ≤ N₁ + 1 := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      have : (Nat.primesLE N₁).card ≤ N₁ + 1 := by
        rw [Nat.primesLE_eq_filter_range]
        exact (card_filter_le _ _).trans (by simp)
      exact_mod_cast this
    have hfN : f N₁ ≤ 1 := by
      simp only [hf]
      have hN0 : (0 : ℝ) < N₁ := by exact_mod_cast (show 0 < N₁ by omega)
      rw [div_le_one hN0]
      have := Real.log_le_sub_one_of_pos hN0
      linarith
    have hfN0 : 0 ≤ f N₁ := by
      simp only [hf]
      exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    have hpiM : 0 ≤ (Nat.primeCounting M : ℝ) * f M := by
      apply mul_nonneg (Nat.cast_nonneg _)
      simp only [hf]
      exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    have hsum : (1 + ε / 2) * ∑ n ∈ Ico N₁ M, (1 : ℝ) / ((n : ℝ) + 1) ≤
        ∑ n ∈ Ico N₁ M, (Nat.primeCounting n : ℝ) * (f n - f (n + 1)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      rw [mul_one_div]
      exact hkey n (mem_Ico.mp hn).1
    have hH := harmonic_Ico_ge N₁ M hM (by omega)
    have hlogM : Real.log M ≤ Real.log ((M : ℝ) + 1) := by
      have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      exact Real.log_le_log hM0 (by linarith)
    have hpiNf : (Nat.primeCounting N₁ : ℝ) * f N₁ ≤ N₁ + 1 := by
      calc (Nat.primeCounting N₁ : ℝ) * f N₁ ≤ (N₁ + 1) * 1 :=
            mul_le_mul hpiN hfN hfN0 (by positivity)
        _ = N₁ + 1 := by ring
    nlinarith
  set R : ℝ := (2 / ε) * (|C| + (N₁ + 1) + 2 * (1 + Real.log N₁)) + 1 with hR
  set M : ℕ := ⌈Real.exp R⌉₊ + N₁ + 2 with hMdef
  have hMN : N₁ ≤ M := by omega
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
  have hMe : Real.exp R ≤ M := by
    have h1 := Nat.le_ceil (Real.exp R)
    have : ((⌈Real.exp R⌉₊ + N₁ + 2 : ℕ) : ℝ) = (⌈Real.exp R⌉₊ : ℝ) + N₁ + 2 := by push_cast; ring
    rw [hMdef, this]
    have : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    linarith
  have hlogM : R ≤ Real.log M := by
    calc R = Real.log (Real.exp R) := (Real.log_exp R).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos R) hMe
  have hup := hC M hM2
  rw [Nat.floor_natCast] at hup
  have hup' : ∑ p ∈ Nat.primesLE M, Real.log p / p ≤ Real.log M + |C| := by
    have := (abs_le.mp (hup.trans (le_abs_self C))).2
    linarith
  have hlow := hlower M hMN
  simp only [hf] at hlow
  have hlogN : 0 ≤ Real.log N₁ := Real.log_natCast_nonneg _
  have hRe : ε / 2 * R = (|C| + (N₁ + 1) + 2 * (1 + Real.log N₁)) + ε / 2 := by
    rw [hR]; field_simp
  have h1 : ε / 2 * R ≤ ε / 2 * Real.log M := mul_le_mul_of_nonneg_left hlogM (by positivity)
  nlinarith

theorem sum_inv_sqfree_ge (w : ℕ) (hw : 2 ≤ w) :
    Real.log w / 2 ≤ ∑ n ∈ (Ico 1 w).filter Squarefree, (1 : ℝ) / n := by
  classical
  have hH : Real.log w ≤ ∑ m ∈ Ico 1 w, (1 : ℝ) / m := by
    have h := log_add_one_le_harmonic (w - 1)
    have e1 : ((w - 1 + 1 : ℕ) : ℝ) = w := by
      have : w - 1 + 1 = w := by omega
      rw [this]
    rw [e1] at h
    refine h.trans (le_of_eq ?_)
    rw [harmonic_eq_sum_Icc]
    push_cast
    apply sum_congr ?_ (fun i _ => by rw [one_div])
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  have hdec : ∀ m ∈ Ico 1 w, ∃ ab : ℕ × ℕ, 0 < ab.1 ∧ 0 < ab.2 ∧ ab.2 ^ 2 * ab.1 = m ∧
      Squarefree ab.1 := by
    intro m hm
    obtain ⟨a, b, ha, hb, hab, hsq⟩ :=
      Nat.sq_mul_squarefree_of_pos (show 0 < m by simp only [mem_Ico] at hm; omega)
    exact ⟨(a, b), ha, hb, hab, hsq⟩
  choose! φ hφ using hdec
  have hinj : Set.InjOn φ (Ico 1 w : Set ℕ) := by
    intro m₁ h₁ m₂ h₂ he
    have e1 := (hφ m₁ h₁).2.2.1
    have e2 := (hφ m₂ h₂).2.2.1
    rw [← e1, ← e2, he]
  have hsub : (Ico 1 w).image φ ⊆ ((Ico 1 w).filter Squarefree) ×ˢ (Ico 1 w) := by
    intro q hq
    rw [mem_image] at hq
    obtain ⟨m, hm, rfl⟩ := hq
    obtain ⟨ha, hb, hab, hsq⟩ := hφ m hm
    have hm' := mem_Ico.mp hm
    have h4 : (φ m).2 ^ 2 ≤ (φ m).2 ^ 2 * (φ m).1 := Nat.le_mul_of_pos_right _ ha
    have h5 : (φ m).1 ≤ (φ m).2 ^ 2 * (φ m).1 :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have h1 : (φ m).1 ≤ m := by omega
    have h2 : (φ m).2 ≤ m := by
      have h3 : (φ m).2 ≤ (φ m).2 ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
    simp only [mem_product, mem_filter, mem_Ico]
    exact ⟨⟨⟨ha, by omega⟩, hsq⟩, hb, by omega⟩
  set F : ℕ × ℕ → ℝ := fun q => (1 / (q.1 : ℝ)) * ((q.2 : ℝ) ^ 2)⁻¹ with hF
  have hFφ : ∀ m ∈ Ico 1 w, F (φ m) = (1 : ℝ) / m := by
    intro m hm
    obtain ⟨ha, hb, hab, _⟩ := hφ m hm
    have hm' : ((φ m).2 : ℝ) ^ 2 * ((φ m).1 : ℝ) = m := by exact_mod_cast hab
    have ha' : (0 : ℝ) < (φ m).1 := by exact_mod_cast ha
    have hb' : (0 : ℝ) < (φ m).2 := by exact_mod_cast hb
    simp only [hF]
    rw [← hm']
    field_simp
  have hb2 : ∑ b ∈ Ico 1 w, ((b : ℝ) ^ 2)⁻¹ ≤ 2 := by
    have h := sum_Ioo_inv_sq_le (α := ℝ) 0 w
    have e : Ioo 0 w = Ico 1 w := by
      ext i; simp only [mem_Ioo, mem_Ico]; omega
    rw [e] at h
    simpa using h
  have hA0 : 0 ≤ ∑ n ∈ (Ico 1 w).filter Squarefree, (1 : ℝ) / n :=
    sum_nonneg (fun n _ => by positivity)
  have key : ∑ m ∈ Ico 1 w, (1 : ℝ) / m ≤ 2 * ∑ n ∈ (Ico 1 w).filter Squarefree, (1 : ℝ) / n := by
    calc ∑ m ∈ Ico 1 w, (1 : ℝ) / m = ∑ m ∈ Ico 1 w, F (φ m) :=
          sum_congr rfl (fun m hm => (hFφ m hm).symm)
      _ = ∑ q ∈ (Ico 1 w).image φ, F q := (sum_image hinj).symm
      _ ≤ ∑ q ∈ ((Ico 1 w).filter Squarefree) ×ˢ (Ico 1 w), F q :=
          sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by simp only [hF]; positivity)
      _ = (∑ n ∈ (Ico 1 w).filter Squarefree, (1 : ℝ) / n) *
            ∑ b ∈ Ico 1 w, ((b : ℝ) ^ 2)⁻¹ := by
          rw [sum_product, sum_mul]
          apply sum_congr rfl
          intro a _
          simp only [hF]
          rw [mul_sum]
      _ ≤ (∑ n ∈ (Ico 1 w).filter Squarefree, (1 : ℝ) / n) * 2 :=
          mul_le_mul_of_nonneg_left hb2 hA0
      _ = 2 * ∑ n ∈ (Ico 1 w).filter Squarefree, (1 : ℝ) / n := by ring
  linarith

theorem selbergG_inv_ge (w : ℕ) (hw : 2 ≤ w) (Q : Finset ℕ) (hQp : ∀ p ∈ Q, p.Prime)
    (hQw : ∀ p, p.Prime → p < w → p ∈ Q) :
    Real.log w / 2 ≤ OMALib.Sieve.selbergG (fun p : ℕ => 1 / (p : ℝ))
      (OMALib.Sieve.levelFamily Q w) := by
  classical
  refine (sum_inv_sqfree_ge w hw).trans ?_
  unfold OMALib.Sieve.selbergG
  set A := (Ico 1 w).filter Squarefree with hA
  have hinj : Set.InjOn Nat.primeFactors (A : Set ℕ) := by
    intro m₁ h₁ m₂ h₂ he
    have e1 := Nat.prod_primeFactors_of_squarefree (mem_filter.mp h₁).2
    have e2 := Nat.prod_primeFactors_of_squarefree (mem_filter.mp h₂).2
    rw [← e1, ← e2, he]
  have hterm : ∀ n ∈ A, (1 : ℝ) / n ≤
      ∏ p ∈ n.primeFactors, OMALib.Sieve.hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
    intro n hn
    have hsq := (mem_filter.mp hn).2
    have e : (1 : ℝ) / n = ∏ p ∈ n.primeFactors, (1 / (p : ℝ)) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      push_cast
      rw [one_div, ← prod_inv_distrib]
      simp only [one_div]
    rw [e]
    apply Finset.prod_le_prod
    · intro p _; positivity
    · intro p hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      unfold OMALib.Sieve.hFun
      apply le_div_self (by positivity)
      · have : 1 / (p : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      · have : 0 ≤ 1 / (p : ℝ) := by positivity
        linarith
  calc ∑ n ∈ A, (1 : ℝ) / n ≤ ∑ n ∈ A,
        ∏ p ∈ n.primeFactors, OMALib.Sieve.hFun (fun p : ℕ => 1 / (p : ℝ)) p := sum_le_sum hterm
    _ = ∑ S ∈ A.image Nat.primeFactors,
        ∏ p ∈ S, OMALib.Sieve.hFun (fun p : ℕ => 1 / (p : ℝ)) p :=
      (sum_image (f := fun S => ∏ p ∈ S, OMALib.Sieve.hFun (fun p : ℕ => 1 / (p : ℝ)) p)
        hinj).symm
    _ ≤ ∑ S ∈ OMALib.Sieve.levelFamily Q w,
        ∏ p ∈ S, OMALib.Sieve.hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro S hS
        rw [mem_image] at hS
        obtain ⟨n, hn, rfl⟩ := hS
        have hn' := mem_filter.mp hn
        have hnr := mem_Ico.mp hn'.1
        simp only [OMALib.Sieve.levelFamily, mem_filter, mem_powerset]
        refine ⟨?_, ?_⟩
        · intro p hp
          apply hQw p (Nat.prime_of_mem_primeFactors hp)
          have := Nat.le_of_mem_primeFactors hp
          omega
        · rw [Nat.prod_primeFactors_of_squarefree hn'.2]; exact hnr.2
      · intro S hS _
        apply prod_nonneg
        intro p hp
        simp only [OMALib.Sieve.levelFamily, mem_filter, mem_powerset] at hS
        have hpQ := hS.1 hp
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hQp p hpQ).two_le
        unfold OMALib.Sieve.hFun
        apply div_nonneg (by positivity)
        have : 1 / (p : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith

theorem surv_card_le (w y : ℕ) (hw : 2 ≤ w) (Q : Finset ℕ) (hQp : ∀ p ∈ Q, p.Prime)
    (hQw : ∀ p, p.Prime → p < w → p ∈ Q) (a : Q → ℕ) (ha : ∀ p, a p < p.1) :
    ((surv Q (Icc 1 y) a).card : ℝ) ≤
      ((y : ℝ) + 1) / (Real.log w / 2) + (w : ℝ) ^ 4 := by
  classical
  let C : ℕ → ℕ → Prop := fun p n => ∃ h : p ∈ Q, n % p = a ⟨p, h⟩
  have hper : ∀ p n, C p n ↔ C p (n % p) := by
    intro p n; simp only [C, Nat.mod_mod]
  have hω : ∀ p ∈ Q, OMALib.Sieve.omega C p = 1 := by
    intro p hp
    unfold OMALib.Sieve.omega
    rw [card_eq_one]
    refine ⟨a ⟨p, hp⟩, ?_⟩
    ext n
    simp only [mem_filter, mem_range, mem_singleton, C]
    constructor
    · rintro ⟨hn, h, he⟩
      rw [Nat.mod_eq_of_lt hn] at he
      exact he
    · rintro rfl
      exact ⟨ha _, hp, Nat.mod_eq_of_lt (ha _)⟩
  have hω0 : ∀ p ∈ Q, 0 < OMALib.Sieve.omega C p := fun p hp => by rw [hω p hp]; norm_num
  have hω1 : ∀ p ∈ Q, OMALib.Sieve.omega C p < p := fun p hp => by
    rw [hω p hp]; exact (hQp p hp).one_lt
  have key := OMALib.Sieve.selberg_residue_level (y + 1) w hw Q hQp C hper hω0 hω1
  have hG : OMALib.Sieve.selbergG (fun p : ℕ => (OMALib.Sieve.omega C p : ℝ) / p)
      (OMALib.Sieve.levelFamily Q w) =
      OMALib.Sieve.selbergG (fun p : ℕ => 1 / (p : ℝ)) (OMALib.Sieve.levelFamily Q w) :=
    OMALib.Sieve.selbergG_congr OMALib.Sieve.levelFamily_subset
      (fun p hp => by rw [hω p hp]; norm_num)
  rw [hG] at key
  have hG2 := selbergG_inv_ge w hw Q hQp hQw
  have hlw : 0 < Real.log w / 2 := by
    have : (1 : ℝ) < w := by exact_mod_cast hw
    have := Real.log_pos this
    positivity
  have h2 : ((y + 1 : ℕ) : ℝ) / OMALib.Sieve.selbergG (fun p : ℕ => 1 / (p : ℝ))
      (OMALib.Sieve.levelFamily Q w) ≤ ((y : ℝ) + 1) / (Real.log w / 2) := by
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) hlw hG2
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (key.trans (add_le_add h2 le_rfl))
  intro j hj
  simp only [surv, mem_filter, mem_Icc] at hj
  simp only [mem_filter, mem_range]
  exact ⟨by omega, fun p hp ⟨h, he⟩ => hj.2 ⟨p, h⟩ he⟩

theorem card_rough_le (y T : ℕ) (hT : 1 ≤ T) (hyT : y ≤ T ^ 3) (S : Finset ℕ)
    (hS : ∀ p, p.Prime → p ≤ T → p ∈ S) :
    ((Icc 1 y).filter (fun j => ∀ p ∈ S, j % p ≠ 0)).card ≤
      1 + Nat.primeCounting y + Nat.primeCounting (Nat.sqrt y) * Nat.primeCounting (y / T) := by
  set J := (Icc 1 y).filter (fun j => ∀ p ∈ S, j % p ≠ 0) with hJ
  have hsplit : J ⊆ {1} ∪ Nat.primesLE y ∪ J.filter (fun j => 1 < j ∧ ¬ j.Prime) := by
    intro j hj
    have hj' := mem_filter.mp hj
    have hjr := mem_Icc.mp hj'.1
    simp only [mem_union, mem_singleton, Nat.mem_primesLE, mem_filter]
    by_cases h1 : j = 1
    · left; left; exact h1
    · by_cases hp : j.Prime
      · left; right; exact ⟨hjr.2, hp⟩
      · right; exact ⟨hj, by omega, hp⟩
  have hcomp : (J.filter (fun j => 1 < j ∧ ¬ j.Prime)).card ≤
      (Nat.primesLE (Nat.sqrt y) ×ˢ Nat.primesLE (y / T)).card := by
    apply card_le_card_of_injOn (fun j => (j.minFac, j / j.minFac))
    · intro j hj
      show (j.minFac, j / j.minFac) ∈ (Nat.primesLE (Nat.sqrt y) ×ˢ Nat.primesLE (y / T) :
        Finset (ℕ × ℕ))
      have hj1 := mem_filter.mp hj
      have hj2 := mem_filter.mp hj1.1
      have hjr := mem_Icc.mp hj2.1
      obtain ⟨hj1lt, hjnp⟩ := hj1.2
      have hpp : j.minFac.Prime := Nat.minFac_prime (by omega)
      have hpT : T < j.minFac := by
        by_contra hle
        push_neg at hle
        exact hj2.2 _ (hS _ hpp hle) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd j))
      have hsq : j.minFac ^ 2 ≤ j := Nat.minFac_sq_le_self (by omega) hjnp
      have hjeq : j.minFac * (j / j.minFac) = j := Nat.mul_div_cancel' (Nat.minFac_dvd j)
      have hm2 : 2 ≤ j / j.minFac := by
        by_contra hlt
        push_neg at hlt
        generalize hmdef : j / j.minFac = m at hlt hjeq
        interval_cases m
        · rw [mul_zero] at hjeq; omega
        · rw [mul_one] at hjeq; exact hjnp (hjeq ▸ hpp)
      have hmp : (j / j.minFac).Prime := by
        by_contra hmnp
        have hmf : ((j / j.minFac).minFac).Prime := Nat.minFac_prime (by omega)
        have hdvd : (j / j.minFac).minFac ∣ j :=
          (Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd j))
        have hle : j.minFac ≤ (j / j.minFac).minFac := Nat.minFac_le_of_dvd hmf.two_le hdvd
        have hmsq : (j / j.minFac).minFac ^ 2 ≤ j / j.minFac :=
          Nat.minFac_sq_le_self (by omega) hmnp
        have h1 : (T + 1) ^ 2 ≤ j / j.minFac :=
          le_trans (Nat.pow_le_pow_left (by omega) 2) (le_trans (Nat.pow_le_pow_left hle 2) hmsq)
        have h2 : (T + 1) * (T + 1) ^ 2 ≤ j.minFac * (j / j.minFac) := Nat.mul_le_mul (by omega) h1
        have h3 : T ^ 3 < (T + 1) * (T + 1) ^ 2 := by
          calc T ^ 3 < (T + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
            _ = (T + 1) * (T + 1) ^ 2 := by ring
        omega
      simp only [mem_product, Nat.mem_primesLE]
      refine ⟨⟨?_, hpp⟩, ⟨?_, hmp⟩⟩
      · rw [Nat.le_sqrt']; omega
      · rw [Nat.le_div_iff_mul_le (by omega)]
        have h4 : (j / j.minFac) * T ≤ (j / j.minFac) * j.minFac := Nat.mul_le_mul_left _ hpT.le
        have h5 : (j / j.minFac) * j.minFac = j := by rw [mul_comm]; exact hjeq
        omega
    · intro j₁ _ j₂ _ he
      simp only [Prod.mk.injEq] at he
      have e1 := Nat.mul_div_cancel' (Nat.minFac_dvd j₁)
      have e2 := Nat.mul_div_cancel' (Nat.minFac_dvd j₂)
      calc j₁ = j₁.minFac * (j₁ / j₁.minFac) := e1.symm
        _ = j₂.minFac * (j₂ / j₂.minFac) := by rw [he.2, he.1]
        _ = j₂ := e2
  have h1 := card_le_card hsplit
  have h2 := card_union_le ({1} ∪ Nat.primesLE y) (J.filter (fun j => 1 < j ∧ ¬ j.Prime))
  have h3 := card_union_le ({1} : Finset ℕ) (Nat.primesLE y)
  rw [card_singleton, Nat.primesLE_card_eq_primeCounting] at h3
  rw [card_product, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
    at hcomp
  omega

end GranvilleH1

end GDevAnalytic

section GDevGL

open Finset Filter Topology

namespace GranvilleH1

theorem log_one_sub_ge {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    -(δ + 2 * δ ^ 2) ≤ Real.log (1 - δ) := by
  have hpos : 0 < 1 - δ := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : -(δ + 2 * δ ^ 2) ≤ 1 - (1 - δ)⁻¹ := by
    rw [show 1 - (1 - δ)⁻¹ = -δ / (1 - δ) by field_simp; ring]
    rw [le_div_iff₀ hpos]
    nlinarith
  linarith

theorem log_one_add_ge {δ : ℝ} (h0 : 0 ≤ δ) : δ - δ ^ 2 ≤ Real.log (1 + δ) := by
  have hpos : 0 < 1 + δ := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : δ - δ ^ 2 ≤ 1 - (1 + δ)⁻¹ := by
    rw [show 1 - (1 + δ)⁻¹ = δ / (1 + δ) by field_simp; ring]
    rw [le_div_iff₀ hpos]
    nlinarith
  linarith

theorem one_sub_pow_ge_exp {V : ℝ} (h0 : 0 ≤ V) (h1 : V < 1) (M : ℕ) :
    Real.exp (-(M * V / (1 - V))) ≤ (1 - V) ^ M := by
  have hpos : 0 < 1 - V := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have hl : -(V / (1 - V)) ≤ Real.log (1 - V) := by
    have e : 1 - (1 - V)⁻¹ = -(V / (1 - V)) := by field_simp; ring
    linarith
  rw [← Real.exp_log (pow_pos hpos M), Real.log_pow]
  apply Real.exp_le_exp.mpr
  have e : -(M * V / (1 - V)) = (M : ℝ) * (-(V / (1 - V))) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg M)

theorem gL_exp_chern {δ ML : ℝ} (h₀ : ℕ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hML : 0 ≤ ML)
    (hh : (h₀ : ℝ) ≤ (1 - 3 * δ) * ML) (hlog : Real.log 2 ≤ δ ^ 2 * ML) :
    Real.exp (-(δ * ML)) ≤ 1 / 2 * (1 - δ) ^ h₀ := by
  have hu0 : 0 < 1 - δ := by linarith
  have hlogδ := log_one_sub_ge hδ0.le (by linarith : δ ≤ 1 / 2)
  have hpow : Real.exp (-(h₀ * (δ + 2 * δ ^ 2))) ≤ (1 - δ) ^ h₀ := by
    rw [← Real.exp_log (pow_pos hu0 h₀), Real.log_pow]
    apply Real.exp_le_exp.mpr
    have e : -(↑h₀ * (δ + 2 * δ ^ 2)) = (h₀ : ℝ) * (-(δ + 2 * δ ^ 2)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hlogδ (Nat.cast_nonneg _)
  have hexp1 : Real.exp (-(δ * ML)) ≤ 1 / 2 * Real.exp (-(h₀ * (δ + 2 * δ ^ 2))) := by
    rw [← Real.exp_log (show (0 : ℝ) < 1 / 2 by norm_num), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hl2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hl2]
    have h1 : (h₀ : ℝ) * (δ + 2 * δ ^ 2) ≤ (1 - 3 * δ) * ML * (δ + 2 * δ ^ 2) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    have h2 : 0 ≤ δ ^ 3 * ML := by positivity
    linarith
  exact hexp1.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))

theorem gL_exp_v {δ L lam Mr : ℝ} (hM : 0 < Mr) (hlam : (1 - 5 * δ) * Mr * L - 1 ≤ lam) :
    Real.exp (-lam / Mr) ≤ Real.exp (-(1 - 5 * δ) * L + 1 / Mr) := by
  apply Real.exp_le_exp.mpr
  have h3 : (1 - 5 * δ) * L - 1 / Mr ≤ lam / Mr := by
    rw [le_div_iff₀ hM, sub_mul, div_mul_cancel₀ _ hM.ne']
    linarith
  rw [neg_div]
  linarith

theorem gL_lam_ge {δ ML lam : ℝ} (h₀ : ℕ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hML : 0 ≤ ML)
    (hlam : lam = (1 - 2 * δ) * h₀) (hh : (1 - 3 * δ) * ML - 1 ≤ (h₀ : ℝ)) :
    (1 - 5 * δ) * ML - 1 ≤ lam := by
  rw [hlam]
  have h1 : (1 - 2 * δ) * ((1 - 3 * δ) * ML - 1) ≤ (1 - 2 * δ) * h₀ :=
    mul_le_mul_of_nonneg_left hh (by linarith)
  have h2 : 0 ≤ δ ^ 2 * ML := by positivity
  linarith

theorem gL_exp_tail {δ E lam : ℝ} (h₀ : ℕ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hlam : lam = (1 - 2 * δ) * h₀) (hkey : E + Real.log 2 ≤ δ ^ 2 * h₀) :
    Real.exp (-lam) * Real.exp (lam * (1 + δ)) / (1 + δ) ^ (h₀ + 1) ≤ Real.exp (-E) / 2 := by
  have hp : 0 < 1 + δ := by linarith
  have hlog := log_one_add_ge hδ0.le
  have e2 : (1 + δ) ^ (h₀ + 1) = Real.exp (((h₀ : ℝ) + 1) * Real.log (1 + δ)) := by
    rw [show ((h₀ : ℝ) + 1) = ((h₀ + 1 : ℕ) : ℝ) by push_cast; ring, ← Real.log_pow,
      Real.exp_log (pow_pos hp _)]
  have e3 : Real.exp (-E) / 2 = Real.exp (-E - Real.log 2) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  rw [e2, ← Real.exp_add, ← Real.exp_sub, e3]
  apply Real.exp_le_exp.mpr
  have h4 : 0 ≤ δ - δ ^ 2 := by
    have := mul_nonneg hδ0.le (by linarith : (0 : ℝ) ≤ 1 - δ)
    linarith
  have h6 : ((h₀ : ℝ) + 1) * (δ - δ ^ 2) ≤ ((h₀ : ℝ) + 1) * Real.log (1 + δ) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have e7 : -lam + lam * (1 + δ) = (1 - 2 * δ) * h₀ * δ := by
    rw [hlam]
    ring
  rw [e7]
  linarith

theorem gL_bound (Lg : Finset ℕ) (M : ℕ) (hLg : ∀ p ∈ Lg, M ≤ p ∧ 0 < p) (hM : 1 ≤ M)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (V : ℝ)
    (hV : V = Real.exp (-(1 - 5 * δ) * (∑ p ∈ Lg, (1 : ℝ) / p) + 1 / M)) (hV1 : V < 1)
    (hC : M * V / (1 - V) + Real.log 2 ≤
      δ ^ 2 * ((1 - 3 * δ) * M * (∑ p ∈ Lg, (1 : ℝ) / p) - 1)) :
    Real.exp (-(M * V / (1 - V))) / 4 ≤ gL Lg M := by
  have hpe := prod_le_exp Lg M hLg (1 - δ) (by linarith only [hδ1]) (by linarith only [hδ0])
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ∑ p ∈ Lg, (1 : ℝ) / p := ⟨_, rfl⟩
  rw [← hL] at hV hC hpe
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact sum_nonneg (fun p hp => by have := (hLg p hp).2; positivity)
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos' : (0 : ℝ) < M := by linarith only [hMR]
  have hMpos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one hM
  have hV0 : 0 < V := by
    rw [hV]
    exact Real.exp_pos _
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = M * V / (1 - V) := ⟨_, rfl⟩
  rw [← hE] at hC ⊢
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact div_nonneg (mul_nonneg hMpos'.le hV0.le) (by linarith only [hV1])
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℕ, h₀ = ⌊(1 - 3 * δ) * M * L⌋₊ := ⟨_, rfl⟩
  have hML0 : 0 ≤ (M : ℝ) * L := mul_nonneg hMpos'.le hL0
  have hx0 : 0 ≤ (1 - 3 * δ) * M * L :=
    mul_nonneg (mul_nonneg (by linarith only [hδ1]) hMpos'.le) hL0
  have hh₀le : (h₀ : ℝ) ≤ (1 - 3 * δ) * M * L := by
    rw [hh₀]
    exact Nat.floor_le hx0
  have hh₀ge : (1 - 3 * δ) * M * L - 1 ≤ (h₀ : ℝ) := by
    have := Nat.lt_floor_add_one ((1 - 3 * δ) * M * L)
    rw [← hh₀] at this
    linarith only [this]
  have hkey : E + Real.log 2 ≤ δ ^ 2 * h₀ := by
    have h1 : δ ^ 2 * ((1 - 3 * δ) * M * L - 1) ≤ δ ^ 2 * h₀ :=
      mul_le_mul_of_nonneg_left hh₀ge (by positivity)
    linarith only [hC, h1]
  have hh₀ML : (h₀ : ℝ) ≤ M * L := by
    have h1 : (1 - 3 * δ) * (M * L) ≤ 1 * (M * L) :=
      mul_le_mul_of_nonneg_right (by linarith only [hδ0]) hML0
    linarith only [h1, hh₀le]
  have hMLδ : Real.log 2 ≤ δ ^ 2 * (M * L) := by
    have h2 : δ ^ 2 * h₀ ≤ δ ^ 2 * (M * L) := mul_le_mul_of_nonneg_left hh₀ML (by positivity)
    linarith only [hkey, h2, hE0]
  have hu0 : 0 < 1 - δ := by linarith only [hδ1]
  have hch := chernoff_lower_tail Lg M hLg (1 - δ) hu0 (by linarith only [hδ0]) h₀
  have hchern : ∑ B ∈ Lg.powerset.filter (fun B => B.card < h₀), Wt Lg M B ≤ 1 / 2 := by
    refine hch.trans ?_
    rw [div_le_iff₀ (pow_pos hu0 h₀)]
    have e : (1 - (1 - δ)) * (M : ℝ) * L = δ * (M * L) := by ring
    rw [e] at hpe
    exact hpe.trans (gL_exp_chern h₀ hδ0 hδ1 hML0 (by linarith only [hh₀le]) hMLδ)
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = (1 - 2 * δ) * h₀ := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by
    rw [hlam]
    exact mul_nonneg (by linarith only [hδ1]) (Nat.cast_nonneg _)
  have hcc := cc_lower M hMpos lam (1 + δ) hlam0 (by linarith only [hδ0]) h₀
  have hlamge : (1 - 5 * δ) * M * L - 1 ≤ lam := by
    have h := gL_lam_ge h₀ hδ0 hδ1 hML0 hlam (by linarith only [hh₀ge])
    linarith only [h]
  have hv0 : Real.exp (-lam / M) ≤ V := by
    rw [hV]
    exact gL_exp_v hMpos' hlamge
  have hmain : Real.exp (-E) ≤ (1 - Real.exp (-lam / M)) ^ M := by
    have h1 : Real.exp (-E) ≤ (1 - V) ^ M := by
      rw [hE]
      exact one_sub_pow_ge_exp hV0.le hV1 M
    exact h1.trans (pow_le_pow_left₀ (by linarith only [hV1]) (by linarith only [hv0]) M)
  have htail := gL_exp_tail h₀ hδ0 hδ1 hlam hkey
  have hgl := gL_lower Lg M hLg h₀
  have hc0 : 0 ≤ cc M h₀ := cc_nonneg M h₀
  have hcc' : Real.exp (-E) / 2 ≤ cc M h₀ := by linarith only [hcc, hmain, htail]
  have hfin : Real.exp (-E) / 4 ≤
      cc M h₀ * (1 - ∑ B ∈ Lg.powerset.filter (fun B => B.card < h₀), Wt Lg M B) := by
    calc Real.exp (-E) / 4 = (Real.exp (-E) / 2) * (1 / 2) := by ring
      _ ≤ cc M h₀ * (1 - ∑ B ∈ Lg.powerset.filter (fun B => B.card < h₀), Wt Lg M B) :=
          mul_le_mul hcc' (by linarith only [hchern]) (by norm_num) hc0
  unfold gL
  linarith only [hfin, hgl]

end GranvilleH1

end GDevGL

section GDevZFun

open Finset Filter Topology MeasureTheory

namespace GranvilleH1

noncomputable def zset (t : ℝ) : Finset ℕ :=
  (range (⌊t⌋₊ + 1)).filter (fun q => q.Prime ∧ (PP q)⁻¹ ≤ Real.log t)

noncomputable def zf (t : ℝ) : ℕ := (zset t).sup id

noncomputable def Pt (t : ℝ) : Finset ℕ := (Icc 2 (zf t)).filter Nat.Prime

theorem prod_one_sub_inv_nonneg (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    0 ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) := by
  apply prod_nonneg
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hs p hp
  rw [sub_nonneg, div_le_one (by linarith)]
  linarith

theorem prod_one_sub_inv_le_one (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    ∏ p ∈ s, (1 - 1 / (p : ℝ)) ≤ 1 := by
  apply prod_le_one
  · intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hs p hp
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  · intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hs p hp
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith

theorem PP_split (a b : ℕ) (hab : a ≤ b) :
    PP b = PP a * ∏ p ∈ (Ioc a b).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  unfold PP
  rw [← prod_union]
  · apply prod_congr _ (fun _ _ => rfl)
    ext p
    simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases h : p ≤ a
      · left; exact ⟨⟨h1, h⟩, hp⟩
      · right; exact ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, by omega⟩, hp⟩
      · exact ⟨⟨hp.two_le, h2⟩, hp⟩
  · rw [disjoint_left]
    intro p h1 h2
    simp only [mem_filter, mem_Icc, mem_Ioc] at h1 h2
    omega

theorem PP_anti {m n : ℕ} (h : m ≤ n) : PP n ≤ PP m := by
  rw [PP_split m n h]
  have h1 := prod_one_sub_inv_le_one ((Ioc m n).filter Nat.Prime)
    (fun p hp => (mem_filter.mp hp).2.two_le)
  have h2 := PP_nonneg m
  calc PP m * ∏ p ∈ (Ioc m n).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤ PP m * 1 :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = PP m := mul_one _

theorem PP_inv_mono {m n : ℕ} (h : m ≤ n) : (PP m)⁻¹ ≤ (PP n)⁻¹ :=
  inv_anti₀ (PP_pos n) (PP_anti h)

theorem zset_mono {t t' : ℝ} (h : t ≤ t') : zset t ⊆ zset t' := by
  intro q hq
  simp only [zset, mem_filter, mem_range] at hq ⊢
  obtain ⟨h1, h2, h3⟩ := hq
  have h2t : 2 ≤ ⌊t⌋₊ := by have := h2.two_le; omega
  have ht : (2 : ℝ) ≤ t := by
    have := Nat.floor_le_floor (show (0 : ℝ) ≤ 0 from le_rfl)
    by_contra hlt
    push_neg at hlt
    have : ⌊t⌋₊ < 2 := Nat.floor_lt' (by norm_num) |>.mpr (by exact_mod_cast hlt)
    omega
  refine ⟨lt_of_lt_of_le h1 (Nat.succ_le_succ (Nat.floor_le_floor h)), h2, ?_⟩
  exact h3.trans (Real.log_le_log (by linarith) h)

theorem zf_mono : Monotone zf := fun _ _ h => sup_mono (zset_mono h)

theorem zf_le_floor (t : ℝ) : zf t ≤ ⌊t⌋₊ := by
  unfold zf
  apply Finset.sup_le
  intro q hq
  simp only [zset, mem_filter, mem_range] at hq
  simp only [id]
  omega

theorem le_zf {t : ℝ} {q : ℕ} (hq : q ∈ zset t) : q ≤ zf t := Finset.le_sup (f := id) hq

theorem zf_mem {t : ℝ} (h : (zset t).Nonempty) : zf t ∈ zset t := by
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup (zset t) h id
  unfold zf
  rw [he]
  exact hi

theorem zf_facts (x y : ℕ) (hx : 3 ≤ x) (hy : 1 ≤ y) (hyx : 2 * y ≤ x)
    (hlow : (PP (2 * y))⁻¹ ≤ Real.log x)
    (hup : ∀ m : ℕ, ((x : ℝ) - 1) / 2 ≤ m → Real.log (2 * x) < (PP m)⁻¹)
    (t : ℝ) (ht : t ∈ Set.Icc (x : ℝ) (2 * x)) :
    y < zf t ∧ (PP (zf t))⁻¹ ≤ Real.log t ∧ ∃ q : ℕ, q.Prime ∧ zf t < q ∧
      PP q = PP (zf t) * (1 - 1 / (q : ℝ)) ∧ Real.log t < (PP q)⁻¹ := by
  obtain ⟨htx, ht2⟩ := ht
  have hxR : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have ht0 : 0 < t := by linarith
  have hfl : x ≤ ⌊t⌋₊ := Nat.le_floor htx
  have hlogxt : Real.log x ≤ Real.log t := Real.log_le_log (by linarith) htx
  have hlogt2 : Real.log t ≤ Real.log (2 * x) := Real.log_le_log ht0 ht2
  obtain ⟨q₀, hq₀p, hq₀1, hq₀2⟩ := Nat.exists_prime_lt_and_le_two_mul y (by omega)
  have hq₀mem : q₀ ∈ zset t := by
    simp only [zset, mem_filter, mem_range]
    refine ⟨by omega, hq₀p, ?_⟩
    calc (PP q₀)⁻¹ ≤ (PP (2 * y))⁻¹ := PP_inv_mono hq₀2
      _ ≤ Real.log x := hlow
      _ ≤ Real.log t := hlogxt
  have hne : (zset t).Nonempty := ⟨q₀, hq₀mem⟩
  have hzmem := zf_mem hne
  have hyz : y < zf t := lt_of_lt_of_le hq₀1 (le_zf hq₀mem)
  simp only [zset, mem_filter, mem_range] at hzmem
  obtain ⟨hz1, hzp, hz3⟩ := hzmem
  set z := zf t with hzdef
  have hzsmall : (z : ℝ) < ((x : ℝ) - 1) / 2 := by
    by_contra hge
    push_neg at hge
    have := hup z hge
    linarith
  have hex : ∃ p, z < p ∧ p.Prime := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (z + 1)
    exact ⟨p, by omega, hp2⟩
  set q := Nat.find hex with hqdef
  obtain ⟨hzq, hqp⟩ := Nat.find_spec hex
  have hqmin : ∀ p, p < q → ¬ (z < p ∧ p.Prime) := fun p hp => Nat.find_min hex hp
  obtain ⟨b, hbp, hb1, hb2⟩ := Nat.exists_prime_lt_and_le_two_mul z (by omega)
  have hqb : q ≤ b := Nat.find_min' hex ⟨hb1, hbp⟩
  have hq2z : q ≤ 2 * z := hqb.trans hb2
  have hqt : q ≤ ⌊t⌋₊ := by
    have h1 : ((2 * z : ℕ) : ℝ) < (x : ℝ) - 1 := by push_cast; linarith
    have h2 : 2 * z < x := by
      have : ((2 * z : ℕ) : ℝ) < (x : ℝ) := by linarith
      exact_mod_cast this
    omega
  refine ⟨hyz, hz3, q, hqp, hzq, ?_, ?_⟩
  · rw [PP_split z q hzq.le]
    congr 1
    have hset : (Ioc z q).filter Nat.Prime = {q} := by
      ext p
      simp only [mem_filter, mem_Ioc, mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_contra hne'
        exact hqmin p (lt_of_le_of_ne h2 hne') ⟨h1, hp⟩
      · rintro rfl
        exact ⟨⟨hzq, le_rfl⟩, hqp⟩
    rw [hset, prod_singleton]
  · by_contra hle
    push_neg at hle
    have hqmem : q ∈ zset t := by
      simp only [zset, mem_filter, mem_range]
      exact ⟨by omega, hqp, hle⟩
    have := le_zf hqmem
    omega

theorem comp_zf_intervalIntegrable (G : ℕ → ℝ) (a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (fun t => G (zf t)) volume a b := by
  have hmeas : Measurable (fun t => G (zf t)) :=
    (measurable_from_nat (f := G)).comp zf_mono.measurable
  set B : ℝ := ∑ n ∈ range (⌊b⌋₊ + 1), |G n| with hB
  refine IntervalIntegrable.mono_fun' (g := fun _ => B) intervalIntegrable_const
    hmeas.aestronglyMeasurable ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine Filter.Eventually.of_forall (fun t ht => ?_)
  have htb : t ≤ b := by
    rw [Set.uIoc_of_le hab] at ht
    exact ht.2
  have hz : zf t ≤ ⌊b⌋₊ := (zf_le_floor t).trans (Nat.floor_le_floor htb)
  simp only [Real.norm_eq_abs]
  exact single_le_sum (f := fun n => |G n|) (fun n _ => abs_nonneg _)
    (mem_range.mpr (by omega))

theorem integral_assembly (x y K : ℕ) (hx : 1 ≤ x) (m : ℝ)
    (h : ∀ t ∈ Set.Icc (x : ℝ) (2 * x), m ≤ ∑ k ∈ range (K + 1),
      (-1 : ℝ) ^ k * ∑ S ∈ (Icc 1 y).powersetCard k, Qf (Pt t) S) :
    m * x ≤ ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ∑ S ∈ (Icc 1 y).powersetCard k,
      ∫ t in (x : ℝ)..(2 * (x : ℝ)), Qf (Pt t) S := by
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hab : (x : ℝ) ≤ 2 * x := by linarith
  have hint : ∀ S, IntervalIntegrable (fun t => Qf (Pt t) S) volume (x : ℝ) (2 * x) :=
    fun S => comp_zf_intervalIntegrable (fun n => Qf ((Icc 2 n).filter Nat.Prime) S) _ _ hab
  have e : ∫ t in (x : ℝ)..(2 * (x : ℝ)), ∑ k ∈ range (K + 1),
        (-1 : ℝ) ^ k * ∑ S ∈ (Icc 1 y).powersetCard k, Qf (Pt t) S
      = ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ∑ S ∈ (Icc 1 y).powersetCard k,
        ∫ t in (x : ℝ)..(2 * (x : ℝ)), Qf (Pt t) S := by
    rw [intervalIntegral.integral_finsetSum
      (f := fun k t => (-1 : ℝ) ^ k * ∑ S ∈ (Icc 1 y).powersetCard k, Qf (Pt t) S)
      (fun k _ => comp_zf_intervalIntegrable (fun n => (-1 : ℝ) ^ k *
        ∑ S ∈ (Icc 1 y).powersetCard k, Qf ((Icc 2 n).filter Nat.Prime) S) _ _ hab)]
    apply sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (f := fun S t => Qf (Pt t) S) (fun S _ => hint S)]
  rw [← e]
  have hF : IntervalIntegrable (fun t => ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k *
      ∑ S ∈ (Icc 1 y).powersetCard k, Qf (Pt t) S) volume (x : ℝ) (2 * x) :=
    comp_zf_intervalIntegrable (fun n => ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k *
      ∑ S ∈ (Icc 1 y).powersetCard k, Qf ((Icc 2 n).filter Nat.Prime) S) _ _ hab
  have hle := intervalIntegral.integral_mono_on hab intervalIntegrable_const hF h
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have e2 : (2 * (x : ℝ) - x) * m = m * x := by ring
  linarith

end GranvilleH1

end GDevZFun

section GDevTerms

open Finset Filter Topology

namespace GranvilleH1

theorem gL_nonneg_of_count (L J : Finset ℕ) (y : ℕ) (hL : ∀ p ∈ L, y < p)
    (hJ : ∀ j ∈ J, j ≤ y) : 0 ≤ (∏ p ∈ L, (p : ℝ)) * gL L J.card := by
  rw [← cov_count L J y hL hJ]
  exact Nat.cast_nonneg _

theorem main_term (P Md Lg : Finset ℕ) (y T m₀ M : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hP : ∀ p ∈ P, p.Prime) (hMd : Md ⊆ P) (hLg : Lg ⊆ P) (hdisj : Disjoint Md Lg)
    (hLgy : ∀ p ∈ Lg, y < p) (hrest : ∀ p ∈ P \ (Md ∪ Lg), p ≤ T)
    (hm₀M : m₀ ≤ M) (hMy : M ≤ y)
    (hJ : (1 + ε) * ((((Icc 1 y).filter fun j => ∀ p ∈ P \ (Md ∪ Lg), j % p ≠ 0).card : ℝ)) *
      ∏ p ∈ Md, (1 - 1 / (p : ℝ)) ≤ m₀ + 1) :
    ε / (1 + ε) * gL Lg M / 4 ^ T ≤
      (((Om P).filter fun a => surv P (Icc 1 y) a = ∅).card : ℝ) / ∏ p ∈ P, (p : ℝ) := by
  have hP0 : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).pos
  have hMd0 : ∀ p ∈ Md, 0 < p := fun p hp => hP0 p (hMd hp)
  have hLg0 : ∀ p ∈ Lg, 0 < p := fun p hp => hP0 p (hLg hp)
  set J := (Icc 1 y).filter fun j => ∀ p ∈ P \ (Md ∪ Lg), j % p ≠ 0 with hJdef
  set N : ℝ := (((Om P).filter fun a => surv P (Icc 1 y) a = ∅).card : ℝ) with hN
  have hPpos : (0 : ℝ) < ∏ p ∈ P, (p : ℝ) := prod_pos fun p hp => by exact_mod_cast hP0 p hp
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have h4T : (0 : ℝ) < 4 ^ T := by positivity
  by_cases hg : gL Lg M < 0
  · have : ε / (1 + ε) * gL Lg M / 4 ^ T < 0 := by
      apply div_neg_of_neg_of_pos _ h4T
      exact mul_neg_of_pos_of_neg (by positivity) hg
    exact this.le.trans (div_nonneg hN0 hPpos.le)
  push_neg at hg
  have hmc := main_count P Md Lg (Icc 1 y) hP0 hMd hLg hdisj
  have hJy : ∀ b, ∀ j ∈ survJ Md J b, j ≤ y := by
    intro b j hj
    have h1 := (mem_filter.mp hj).1
    have h2 := (mem_filter.mp h1).1
    exact (mem_Icc.mp h2).2
  have hcount : ∀ b, ((((Om Lg).filter fun c => ∀ j ∈ survJ Md J b, cov Lg c j).card : ℕ) : ℝ) =
      (∏ p ∈ Lg, (p : ℝ)) * gL Lg (survJ Md J b).card :=
    fun b => cov_count Lg (survJ Md J b) y hLgy (hJy b)
  have hmcR : ∑ b ∈ Om Md, (∏ p ∈ Lg, (p : ℝ)) * gL Lg (survJ Md J b).card ≤ N := by
    have h1 := (Nat.cast_le (α := ℝ)).mpr hmc
    rw [Nat.cast_sum] at h1
    calc ∑ b ∈ Om Md, (∏ p ∈ Lg, (p : ℝ)) * gL Lg (survJ Md J b).card
        = ∑ b ∈ Om Md,
            ((((Om Lg).filter fun c => ∀ j ∈ survJ Md J b, cov Lg c j).card : ℕ) : ℝ) :=
          sum_congr rfl (fun b _ => (hcount b).symm)
      _ ≤ N := h1
  set good := (Om Md).filter fun b => ¬ m₀ < (survJ Md J b).card with hgood
  set bad := (Om Md).filter fun b => m₀ < (survJ Md J b).card with hbad
  have hLgpos : (0 : ℝ) < ∏ p ∈ Lg, (p : ℝ) := prod_pos fun p hp => by exact_mod_cast hLg0 p hp
  have hgoodsum : (good.card : ℝ) * ((∏ p ∈ Lg, (p : ℝ)) * gL Lg M) ≤
      ∑ b ∈ Om Md, (∏ p ∈ Lg, (p : ℝ)) * gL Lg (survJ Md J b).card := by
    calc (good.card : ℝ) * ((∏ p ∈ Lg, (p : ℝ)) * gL Lg M)
        = ∑ b ∈ good, (∏ p ∈ Lg, (p : ℝ)) * gL Lg M := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ good, (∏ p ∈ Lg, (p : ℝ)) * gL Lg (survJ Md J b).card := by
          apply sum_le_sum
          intro b hb
          have hb' := (mem_filter.mp hb).2
          push_neg at hb'
          apply mul_le_mul_of_nonneg_left _ hLgpos.le
          exact gL_anti Lg y hLgy (hb'.trans hm₀M) hMy
      _ ≤ ∑ b ∈ Om Md, (∏ p ∈ Lg, (p : ℝ)) * gL Lg (survJ Md J b).card := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro b _ _
          exact gL_nonneg_of_count Lg (survJ Md J b) y hLgy (hJy b)
  have hmarkov := markov_survJ Md J hMd0 m₀
  have hsplit : (good.card : ℝ) + bad.card = ∏ p ∈ Md, (p : ℝ) := by
    have h1 := card_filter_add_card_filter_not (s := Om Md) (fun b => m₀ < (survJ Md J b).card)
    have h2 := card_Om Md
    have : (bad.card + good.card : ℕ) = ∏ p ∈ Md, p := by rw [hbad, hgood, h1, h2]
    have h3 : ((bad.card + good.card : ℕ) : ℝ) = ((∏ p ∈ Md, p : ℕ) : ℝ) := by rw [this]
    push_cast at h3
    linarith
  have hMdpos : (0 : ℝ) < ∏ p ∈ Md, (p : ℝ) := prod_pos fun p hp => by exact_mod_cast hMd0 p hp
  have hprodsub : ∏ p ∈ Md, ((p : ℝ) - 1) = (∏ p ∈ Md, (p : ℝ)) * ∏ p ∈ Md, (1 - 1 / (p : ℝ)) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have : (p : ℝ) ≠ 0 := by exact_mod_cast (hMd0 p hp).ne'
    field_simp
  have hbadle : (bad.card : ℝ) * (1 + ε) ≤ ∏ p ∈ Md, (p : ℝ) := by
    have hm1 : (0 : ℝ) < (m₀ : ℝ) + 1 := by positivity
    have h1 : (bad.card : ℝ) * ((m₀ : ℝ) + 1) ≤ (J.card : ℝ) * ∏ p ∈ Md, ((p : ℝ) - 1) := hmarkov
    rw [hprodsub] at h1
    have h2 : (bad.card : ℝ) * ((m₀ : ℝ) + 1) * (1 + ε) ≤
        (∏ p ∈ Md, (p : ℝ)) * ((1 + ε) * J.card * ∏ p ∈ Md, (1 - 1 / (p : ℝ))) := by
      have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1 + ε by linarith)
      calc (bad.card : ℝ) * ((m₀ : ℝ) + 1) * (1 + ε) ≤
          (J.card : ℝ) * ((∏ p ∈ Md, (p : ℝ)) * ∏ p ∈ Md, (1 - 1 / (p : ℝ))) * (1 + ε) := this
        _ = (∏ p ∈ Md, (p : ℝ)) * ((1 + ε) * J.card * ∏ p ∈ Md, (1 - 1 / (p : ℝ))) := by ring
    have h3 : (∏ p ∈ Md, (p : ℝ)) * ((1 + ε) * J.card * ∏ p ∈ Md, (1 - 1 / (p : ℝ))) ≤
        (∏ p ∈ Md, (p : ℝ)) * ((m₀ : ℝ) + 1) := mul_le_mul_of_nonneg_left hJ hMdpos.le
    have h4 : (bad.card : ℝ) * (1 + ε) * ((m₀ : ℝ) + 1) ≤ (∏ p ∈ Md, (p : ℝ)) * ((m₀ : ℝ) + 1) := by
      nlinarith
    exact le_of_mul_le_mul_right h4 hm1
  have hgoodge : ε / (1 + ε) * ∏ p ∈ Md, (p : ℝ) ≤ good.card := by
    have h1e : (0 : ℝ) < 1 + ε := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ h1e]
    nlinarith
  have hrestsub : P \ (Md ∪ Lg) ⊆ (range (T + 1)).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le (hrest p hp), hP p (mem_sdiff.mp hp).1⟩
  have hrestle : ∏ p ∈ P \ (Md ∪ Lg), p ≤ 4 ^ T := by
    calc ∏ p ∈ P \ (Md ∪ Lg), p ≤ ∏ p ∈ (range (T + 1)).filter Nat.Prime, p :=
          prod_le_prod_of_subset_of_one_le' hrestsub
            (fun p hp _ => (mem_filter.mp hp).2.one_lt.le)
      _ = primorial T := rfl
      _ ≤ 4 ^ T := primorial_le_four_pow T
  have hrestleR : ∏ p ∈ P \ (Md ∪ Lg), (p : ℝ) ≤ 4 ^ T := by
    have := (Nat.cast_le (α := ℝ)).mpr hrestle
    push_cast at this
    exact this
  have hPsplit : ∏ p ∈ P, (p : ℝ) =
      (∏ p ∈ P \ (Md ∪ Lg), (p : ℝ)) * ((∏ p ∈ Md, (p : ℝ)) * ∏ p ∈ Lg, (p : ℝ)) := by
    rw [← prod_union hdisj, prod_sdiff (union_subset hMd hLg)]
  have hPle : ∏ p ∈ P, (p : ℝ) ≤ 4 ^ T * ((∏ p ∈ Md, (p : ℝ)) * ∏ p ∈ Lg, (p : ℝ)) := by
    rw [hPsplit]
    exact mul_le_mul_of_nonneg_right hrestleR (by positivity)
  have hNlow : ε / (1 + ε) * gL Lg M * ((∏ p ∈ Md, (p : ℝ)) * ∏ p ∈ Lg, (p : ℝ)) ≤ N := by
    have h1 : ε / (1 + ε) * (∏ p ∈ Md, (p : ℝ)) * ((∏ p ∈ Lg, (p : ℝ)) * gL Lg M) ≤
        (good.card : ℝ) * ((∏ p ∈ Lg, (p : ℝ)) * gL Lg M) :=
      mul_le_mul_of_nonneg_right hgoodge (mul_nonneg hLgpos.le hg)
    calc ε / (1 + ε) * gL Lg M * ((∏ p ∈ Md, (p : ℝ)) * ∏ p ∈ Lg, (p : ℝ))
        = ε / (1 + ε) * (∏ p ∈ Md, (p : ℝ)) * ((∏ p ∈ Lg, (p : ℝ)) * gL Lg M) := by ring
      _ ≤ (good.card : ℝ) * ((∏ p ∈ Lg, (p : ℝ)) * gL Lg M) := h1
      _ ≤ _ := hgoodsum
      _ ≤ N := hmcR
  rw [div_le_div_iff₀ h4T hPpos]
  have hA : 0 ≤ ε / (1 + ε) * gL Lg M := mul_nonneg (by positivity) hg
  calc ε / (1 + ε) * gL Lg M * ∏ p ∈ P, (p : ℝ) ≤
      ε / (1 + ε) * gL Lg M * (4 ^ T * ((∏ p ∈ Md, (p : ℝ)) * ∏ p ∈ Lg, (p : ℝ))) :=
        mul_le_mul_of_nonneg_left hPle hA
    _ = ε / (1 + ε) * gL Lg M * ((∏ p ∈ Md, (p : ℝ)) * ∏ p ∈ Lg, (p : ℝ)) * 4 ^ T := by ring
    _ ≤ N * 4 ^ T := mul_le_mul_of_nonneg_right hNlow h4T.le

theorem factor_mem (S : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    0 ≤ 1 - ((S.image fun j => j % p).card : ℝ) / p ∧
      1 - ((S.image fun j => j % p).card : ℝ) / p ≤ 1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hc : ((S.image fun j => j % p).card : ℝ) ≤ p := by exact_mod_cast card_image_mod_le S hp
  constructor
  · rw [sub_nonneg, div_le_one hpR]; exact hc
  · have : 0 ≤ ((S.image fun j => j % p).card : ℝ) / p := by positivity
    linarith

theorem tail_term (P Q Lg : Finset ℕ) (y K : ℕ) (Mw : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hQ : Q ⊆ P) (hLg : Lg ⊆ P) (hdisj : Disjoint Q Lg)
    (hLgy : ∀ p ∈ Lg, y < p) (hKy : K ≤ y)
    (hMw : ∀ a ∈ Om Q, ((surv Q (Icc 1 y) a).card : ℝ) ≤ Mw) :
    ∑ S ∈ (Icc 1 y).powersetCard K, Qf P S ≤
      (∏ p ∈ Lg, (1 - 1 / (p : ℝ))) ^ K * (Mw ^ K / K.factorial) := by
  classical
  have hP0 : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).pos
  have hQ0 : ∀ p ∈ Q, 0 < p := fun p hp => hP0 p (hQ hp)
  set f : Finset ℕ → ℕ → ℝ := fun S p => 1 - ((S.image fun j => j % p).card : ℝ) / p with hf
  have hqL0 : 0 ≤ ∏ p ∈ Lg, (1 - 1 / (p : ℝ)) := by
    apply prod_nonneg
    intro p hp
    have h2 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p (hLg hp)).one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]
    exact h2
  have hterm : ∀ S ∈ (Icc 1 y).powersetCard K,
      Qf P S ≤ (∏ p ∈ Lg, (1 - 1 / (p : ℝ))) ^ K * Qf Q S := by
    intro S hS
    have hS' := mem_powersetCard.mp hS
    have hQL : Q ∪ Lg ⊆ P := union_subset hQ hLg
    have h1 : Qf P S ≤ ∏ p ∈ Q ∪ Lg, f S p := by
      unfold Qf
      rw [← prod_sdiff hQL]
      have hA : ∏ p ∈ P \ (Q ∪ Lg), f S p ≤ 1 :=
        prod_le_one (fun p hp => (factor_mem S (hP0 p (mem_sdiff.mp hp).1)).1)
          (fun p hp => (factor_mem S (hP0 p (mem_sdiff.mp hp).1)).2)
      have hB : 0 ≤ ∏ p ∈ Q ∪ Lg, f S p :=
        prod_nonneg (fun p hp => (factor_mem S (hP0 p (hQL hp))).1)
      calc (∏ p ∈ P \ (Q ∪ Lg), f S p) * ∏ p ∈ Q ∪ Lg, f S p ≤ 1 * ∏ p ∈ Q ∪ Lg, f S p :=
            mul_le_mul_of_nonneg_right hA hB
        _ = ∏ p ∈ Q ∪ Lg, f S p := one_mul _
    rw [prod_union hdisj] at h1
    have h2 : ∏ p ∈ Lg, f S p ≤ (∏ p ∈ Lg, (1 - 1 / (p : ℝ))) ^ K := by
      rw [← prod_pow]
      apply Finset.prod_le_prod
      · intro p hp; exact (factor_mem S (hP0 p (hLg hp))).1
      · intro p hp
        have hlt : ∀ j ∈ S, j < p := by
          intro j hj
          have := mem_Icc.mp (hS'.1 hj)
          have := hLgy p hp
          omega
        simp only [hf]
        rw [image_mod_card_of_lt hlt, hS'.2]
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP0 p (hLg hp))
        have hb := one_add_mul_le_pow (a := -(1 / (p : ℝ))) (by
          have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hp1
          linarith) K
        have e1 : (1 : ℝ) + K * -(1 / (p : ℝ)) = 1 - K / p := by ring
        have e2 : (1 : ℝ) + -(1 / (p : ℝ)) = 1 - 1 / p := by ring
        rw [e1, e2] at hb
        exact hb
    have hQnn : 0 ≤ ∏ p ∈ Q, f S p := prod_nonneg (fun p hp => (factor_mem S (hQ0 p hp)).1)
    calc Qf P S ≤ (∏ p ∈ Q, f S p) * ∏ p ∈ Lg, f S p := h1
      _ ≤ (∏ p ∈ Q, f S p) * (∏ p ∈ Lg, (1 - 1 / (p : ℝ))) ^ K :=
          mul_le_mul_of_nonneg_left h2 hQnn
      _ = (∏ p ∈ Lg, (1 - 1 / (p : ℝ))) ^ K * Qf Q S := by rw [mul_comm]; rfl
  have hsumQ : ∑ S ∈ (Icc 1 y).powersetCard K, Qf Q S ≤ Mw ^ K / K.factorial := by
    have hid := sum_Qf_identity Q (Icc 1 y) hQ0 K
    have hQpos : (0 : ℝ) < ∏ p ∈ Q, (p : ℝ) := prod_pos fun p hp => by exact_mod_cast hQ0 p hp
    have hbound : ∑ a ∈ Om Q, (((surv Q (Icc 1 y) a).card.choose K : ℕ) : ℝ) ≤
        ∑ a ∈ Om Q, Mw ^ K / K.factorial := by
      apply sum_le_sum
      intro a ha
      have h1 := Nat.choose_le_pow_div (α := ℝ) K (surv Q (Icc 1 y) a).card
      have h2 : (((surv Q (Icc 1 y) a).card : ℝ)) ^ K ≤ Mw ^ K :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hMw a ha) K
      calc (((surv Q (Icc 1 y) a).card.choose K : ℕ) : ℝ) ≤
          (((surv Q (Icc 1 y) a).card : ℝ)) ^ K / K.factorial := by exact_mod_cast h1
        _ ≤ Mw ^ K / K.factorial :=
          div_le_div_of_nonneg_right h2 (by positivity)
    rw [sum_const, nsmul_eq_mul, card_Om] at hbound
    push_cast at hbound
    rw [← hid] at hbound
    have := le_of_mul_le_mul_left (by linarith [hbound] : (∏ p ∈ Q, (p : ℝ)) *
      ∑ S ∈ (Icc 1 y).powersetCard K, Qf Q S ≤ (∏ p ∈ Q, (p : ℝ)) * (Mw ^ K / K.factorial)) hQpos
    exact this
  calc ∑ S ∈ (Icc 1 y).powersetCard K, Qf P S ≤
      ∑ S ∈ (Icc 1 y).powersetCard K, (∏ p ∈ Lg, (1 - 1 / (p : ℝ))) ^ K * Qf Q S :=
        sum_le_sum hterm
    _ = (∏ p ∈ Lg, (1 - 1 / (p : ℝ))) ^ K * ∑ S ∈ (Icc 1 y).powersetCard K, Qf Q S := by
        rw [mul_sum]
    _ ≤ (∏ p ∈ Lg, (1 - 1 / (p : ℝ))) ^ K * (Mw ^ K / K.factorial) :=
        mul_le_mul_of_nonneg_left hsumQ (pow_nonneg hqL0 K)

end GranvilleH1

end GDevTerms

section GDevCore

open Finset Filter Topology

namespace GranvilleH1

theorem L_bounds (Lg : Finset ℕ) (y : ℕ) (hLg : ∀ p ∈ Lg, y < p) (hy : 1 ≤ y) :
    ∑ p ∈ Lg, (1 : ℝ) / p ≤ -Real.log (∏ p ∈ Lg, (1 - 1 / (p : ℝ))) ∧
    -Real.log (∏ p ∈ Lg, (1 - 1 / (p : ℝ))) ≤ ∑ p ∈ Lg, (1 : ℝ) / p + 4 / ((y : ℝ) + 1) := by
  have hp2 : ∀ p ∈ Lg, (2 : ℝ) ≤ p := fun p hp => by
    have := hLg p hp
    exact_mod_cast (show 2 ≤ p by omega)
  have hpos : ∀ p ∈ Lg, (0 : ℝ) < 1 - 1 / (p : ℝ) := by
    intro p hp
    have := hp2 p hp
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  rw [Real.log_prod (fun p hp => (hpos p hp).ne')]
  constructor
  · rw [← sum_neg_distrib]
    apply sum_le_sum
    intro p hp
    have := Real.log_le_sub_one_of_pos (hpos p hp)
    linarith
  · have hsq : ∑ p ∈ Lg, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / ((y : ℝ) + 1) := by
      have hsub : Lg ⊆ Ioo y (Lg.sup id + 1) := by
        intro p hp
        simp only [mem_Ioo]
        exact ⟨hLg p hp, Nat.lt_succ_of_le (le_sup (f := id) hp)⟩
      have e : ∑ p ∈ Lg, (1 : ℝ) / (p : ℝ) ^ 2 = ∑ p ∈ Lg, ((p : ℝ) ^ 2)⁻¹ := by
        simp only [one_div]
      rw [e]
      calc ∑ p ∈ Lg, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ Ioo y (Lg.sup id + 1), ((i : ℝ) ^ 2)⁻¹ :=
            sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
        _ ≤ 2 / ((y : ℝ) + 1) := sum_Ioo_inv_sq_le y _
    have hterm : ∀ p ∈ Lg, -Real.log (1 - 1 / (p : ℝ)) ≤ 1 / p + 2 * (1 / (p : ℝ) ^ 2) := by
      intro p hp
      have h2 := hp2 p hp
      have hu : 1 / (p : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have h3 := log_one_sub_ge (δ := 1 / (p : ℝ)) (by positivity) hu
      have e : (1 / (p : ℝ)) ^ 2 = 1 / (p : ℝ) ^ 2 := by rw [div_pow, one_pow]
      rw [e] at h3
      linarith
    rw [← sum_neg_distrib]
    calc ∑ p ∈ Lg, -Real.log (1 - 1 / (p : ℝ)) ≤
        ∑ p ∈ Lg, (1 / (p : ℝ) + 2 * (1 / (p : ℝ) ^ 2)) := sum_le_sum hterm
      _ = ∑ p ∈ Lg, (1 : ℝ) / p + 2 * ∑ p ∈ Lg, 1 / (p : ℝ) ^ 2 := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ ∑ p ∈ Lg, (1 : ℝ) / p + 4 / ((y : ℝ) + 1) := by
          have h4 : 2 * ∑ p ∈ Lg, 1 / (p : ℝ) ^ 2 ≤ 4 / ((y : ℝ) + 1) := by
            calc 2 * ∑ p ∈ Lg, 1 / (p : ℝ) ^ 2 ≤ 2 * (2 / ((y : ℝ) + 1)) := by linarith
              _ = 4 / ((y : ℝ) + 1) := by ring
          linarith

theorem tail_exp (q Mw : ℝ) (K : ℕ) (hq : 0 ≤ q) (hMw : 0 ≤ Mw)
    (h : Real.exp 2 * (q * Mw) ≤ K) : q ^ K * (Mw ^ K / K.factorial) ≤ Real.exp (-(K : ℝ)) := by
  have he2 : 0 < Real.exp 2 := Real.exp_pos 2
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h1 : q * Mw ≤ K / Real.exp 2 := by rw [le_div_iff₀ he2]; linarith
  have h2 : (q * Mw) ^ K ≤ ((K : ℝ) / Real.exp 2) ^ K :=
    pow_le_pow_left₀ (mul_nonneg hq hMw) h1 K
  have h3 := Real.pow_div_factorial_le_exp (K : ℝ) hK0 K
  have hfac : (0 : ℝ) < K.factorial := by positivity
  have e1 : q ^ K * (Mw ^ K / K.factorial) = (q * Mw) ^ K / K.factorial := by
    rw [mul_pow, mul_div_assoc]
  have e2 : ((K : ℝ) / Real.exp 2) ^ K / K.factorial =
      ((K : ℝ) ^ K / K.factorial) * Real.exp (-(2 * (K : ℝ))) := by
    rw [div_pow, ← Real.exp_nat_mul, Real.exp_neg]
    field_simp
  have e3 : Real.exp (K : ℝ) * Real.exp (-(2 * (K : ℝ))) = Real.exp (-(K : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1]
  calc (q * Mw) ^ K / K.factorial ≤ ((K : ℝ) / Real.exp 2) ^ K / K.factorial :=
        div_le_div_of_nonneg_right h2 hfac.le
    _ = ((K : ℝ) ^ K / K.factorial) * Real.exp (-(2 * (K : ℝ))) := e2
    _ ≤ Real.exp (K : ℝ) * Real.exp (-(2 * (K : ℝ))) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = Real.exp (-(K : ℝ)) := e3

theorem core_gL (Lg : Finset ℕ) (M : ℕ) (hLg : ∀ p ∈ Lg, M ≤ p ∧ 0 < p) (hM1 : 1 ≤ M)
    (δ qt qbar c4 LL Vbar : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hqt0 : 0 < qt) (hqtq : qt ≤ qbar)
    (hL1 : ∑ p ∈ Lg, (1 : ℝ) / p ≤ -Real.log qt)
    (hL2 : -Real.log qt ≤ ∑ p ∈ Lg, (1 : ℝ) / p + c4)
    (hqtLL : -Real.log qt ≤ LL)
    (hVbar : qbar * Real.exp (c4 + 5 * δ * LL + 1 / (M : ℝ)) ≤ Vbar) (hVbar1 : Vbar < 1)
    (hC : M * Vbar / (1 - Vbar) + Real.log 2 ≤
      δ ^ 2 * ((1 - 3 * δ) * M * (-Real.log qbar - c4) - 1)) :
    Real.exp (-(M * Vbar / (1 - Vbar))) / 4 ≤ gL Lg M := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ∑ p ∈ Lg, (1 : ℝ) / p := ⟨_, rfl⟩
  rw [← hL] at hL1 hL2
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hMpos : (0 : ℝ) < M := by linarith only [hMR]
  have hLle : L ≤ LL := by linarith only [hL1, hqtLL]
  have hLmin : -Real.log qbar - c4 ≤ L := by
    have h1 : Real.log qt ≤ Real.log qbar := Real.log_le_log hqt0 hqtq
    linarith only [h1, hL2]
  obtain ⟨Vt, hVt⟩ : ∃ Vt : ℝ, Vt = Real.exp (-(1 - 5 * δ) * L + 1 / M) := ⟨_, rfl⟩
  have hVtVbar : Vt ≤ Vbar := by
    refine le_trans ?_ hVbar
    rw [hVt]
    have h1 : -(1 - 5 * δ) * L + 1 / M ≤ Real.log qt + (c4 + 5 * δ * LL + 1 / (M : ℝ)) := by
      have h2 : δ * L ≤ δ * LL := mul_le_mul_of_nonneg_left hLle hδ0.le
      have e1 : -(1 - 5 * δ) * L = -L + 5 * (δ * L) := by ring
      have e2 : 5 * δ * LL = 5 * (δ * LL) := by ring
      rw [e1, e2]
      linarith only [hL2, h2]
    calc Real.exp (-(1 - 5 * δ) * L + 1 / M)
        ≤ Real.exp (Real.log qt + (c4 + 5 * δ * LL + 1 / (M : ℝ))) := Real.exp_le_exp.mpr h1
      _ = qt * Real.exp (c4 + 5 * δ * LL + 1 / (M : ℝ)) := by
          rw [Real.exp_add, Real.exp_log hqt0]
      _ ≤ qbar * Real.exp (c4 + 5 * δ * LL + 1 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hqtq (Real.exp_pos _).le
  have hVt1 : Vt < 1 := lt_of_le_of_lt hVtVbar hVbar1
  have hEt : M * Vt / (1 - Vt) ≤ M * Vbar / (1 - Vbar) := by
    rw [div_le_div_iff₀ (by linarith only [hVt1]) (by linarith only [hVbar1])]
    have h1 : (M : ℝ) * Vt ≤ M * Vbar := mul_le_mul_of_nonneg_left hVtVbar hMpos.le
    have e1 : (M : ℝ) * Vt * (1 - Vbar) = M * Vt - M * Vt * Vbar := by ring
    have e2 : (M : ℝ) * Vbar * (1 - Vt) = M * Vbar - M * Vt * Vbar := by ring
    rw [e1, e2]
    linarith only [h1]
  have hCt : M * Vt / (1 - Vt) + Real.log 2 ≤ δ ^ 2 * ((1 - 3 * δ) * M * L - 1) := by
    have h1 : δ ^ 2 * ((1 - 3 * δ) * M * (-Real.log qbar - c4) - 1) ≤
        δ ^ 2 * ((1 - 3 * δ) * M * L - 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h2 : 0 ≤ (1 - 3 * δ) * (M : ℝ) := mul_nonneg (by linarith only [hδ1]) hMpos.le
      have h3 := mul_le_mul_of_nonneg_left hLmin h2
      linarith only [h3]
    linarith only [hEt, hC, h1]
  have hgL := gL_bound Lg M hLg hM1 δ hδ0 hδ1 Vt (by rw [hVt, hL]) hVt1
    (by rw [← hL]; exact hCt)
  have hEexp : Real.exp (-(M * Vbar / (1 - Vbar))) ≤ Real.exp (-(M * Vt / (1 - Vt))) :=
    Real.exp_le_exp.mpr (by linarith only [hEt])
  linarith only [hgL, hEexp]

theorem core_key (x y K T w M m₀ : ℕ) (ε δ Vbar : ℝ)
    (hx : 3 ≤ x) (hy2 : 2 ≤ y) (hyx : 2 * y ≤ x)
    (hlow : (PP (2 * y))⁻¹ ≤ Real.log x)
    (hup : ∀ m : ℕ, ((x : ℝ) - 1) / 2 ≤ m → Real.log (2 * x) < (PP m)⁻¹)
    (hT1 : 1 ≤ T) (hTy : T < y) (hyT3 : y ≤ T ^ 3)
    (hw2 : 2 ≤ w) (hwy : w ≤ y)
    (hKodd : Odd K) (hKy : K ≤ y)
    (hm₀M : m₀ ≤ M) (hMy : M ≤ y) (hM1 : 1 ≤ M)
    (hε : 0 < ε)
    (hJB : (1 + ε) * (((1 + Nat.primeCounting y +
      Nat.primeCounting (Nat.sqrt y) * Nat.primeCounting (y / T) : ℕ) : ℝ)) * (PP y / PP T) ≤
        m₀ + 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hVbar : 1 / (Real.log x * (1 - 1 / (y : ℝ)) * PP y) *
      Real.exp (4 / ((y : ℝ) + 1) + 5 * δ * Real.log (Real.log (2 * x)) + 1 / (M : ℝ)) ≤ Vbar)
    (hVbar1 : Vbar < 1)
    (hC : M * Vbar / (1 - Vbar) + Real.log 2 ≤ δ ^ 2 * ((1 - 3 * δ) * M *
      (-Real.log (1 / (Real.log x * (1 - 1 / (y : ℝ)) * PP y)) - 4 / ((y : ℝ) + 1)) - 1))
    (htail : Real.exp 2 * (1 / (Real.log x * (1 - 1 / (y : ℝ)) * PP y) *
      (((y : ℝ) + 1) / (Real.log w / 2) + (w : ℝ) ^ 4)) ≤ K)
    (t : ℝ) (ht : t ∈ Set.Icc (x : ℝ) (2 * x)) :
    ε / (1 + ε) * (Real.exp (-(M * Vbar / (1 - Vbar))) / 4) / 4 ^ T - Real.exp (-(K : ℝ)) ≤
      ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ∑ S ∈ (Icc 1 y).powersetCard k, Qf (Pt t) S := by
  have hxR : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have hyR : (2 : ℝ) ≤ y := by exact_mod_cast hy2
  have hy1' : 1 ≤ y := le_trans one_le_two hy2
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith only [hxR])
  have hy1 : 0 < 1 - 1 / (y : ℝ) := by
    have : 1 / (y : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith only [hyR]) (by norm_num)]
      linarith only [hyR]
    linarith only [this]
  have hPPy := PP_pos y
  obtain ⟨qbar, hqbar⟩ : ∃ q : ℝ, q = 1 / (Real.log x * (1 - 1 / (y : ℝ)) * PP y) := ⟨_, rfl⟩
  rw [← hqbar] at hVbar hC htail
  obtain ⟨hyz, hzlog, q, hqp, hzq, hPPq, hlogq⟩ := zf_facts x y hx hy1' hyx hlow hup t ht
  have ht3 : (3 : ℝ) ≤ t := le_trans hxR ht.1
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith only [ht3])
  have hlogxt : Real.log x ≤ Real.log t := Real.log_le_log (by linarith only [hxR]) ht.1
  have hlogt2 : Real.log t ≤ Real.log (2 * x) := Real.log_le_log (by linarith only [ht3]) ht.2
  have hPt : Pt t = (Icc 2 (zf t)).filter Nat.Prime := rfl
  generalize hz : zf t = z at hyz hzlog hzq hPPq hPt
  obtain ⟨Md, hMd⟩ : ∃ Md : Finset ℕ, Md = (Ioc T y).filter Nat.Prime := ⟨_, rfl⟩
  obtain ⟨Lg, hLg⟩ : ∃ Lg : Finset ℕ, Lg = (Ioc y z).filter Nat.Prime := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset ℕ, Q = (range w).filter Nat.Prime := ⟨_, rfl⟩
  have hP : ∀ p ∈ Pt t, p.Prime := fun p hp => by
    rw [hPt] at hp
    exact (mem_filter.mp hp).2
  have hP0 : ∀ p ∈ Pt t, 0 < p := fun p hp => (hP p hp).pos
  have hMdP : Md ⊆ Pt t := by
    intro p hp
    rw [hMd, mem_filter, mem_Ioc] at hp
    rw [hPt, mem_filter, mem_Icc]
    exact ⟨⟨hp.2.two_le, hp.1.2.trans hyz.le⟩, hp.2⟩
  have hLgP : Lg ⊆ Pt t := by
    intro p hp
    rw [hLg, mem_filter, mem_Ioc] at hp
    rw [hPt, mem_filter, mem_Icc]
    exact ⟨⟨hp.2.two_le, hp.1.2⟩, hp.2⟩
  have hQP : Q ⊆ Pt t := by
    intro p hp
    rw [hQ, mem_filter, mem_range] at hp
    rw [hPt, mem_filter, mem_Icc]
    exact ⟨⟨hp.2.two_le, (hp.1.le.trans hwy).trans hyz.le⟩, hp.2⟩
  have hdisj : Disjoint Md Lg := by
    rw [disjoint_left]
    intro p h1 h2
    rw [hMd, mem_filter, mem_Ioc] at h1
    rw [hLg, mem_filter, mem_Ioc] at h2
    exact absurd h1.1.2 (not_le.mpr h2.1.1)
  have hdisjQ : Disjoint Q Lg := by
    rw [disjoint_left]
    intro p h1 h2
    rw [hQ, mem_filter, mem_range] at h1
    rw [hLg, mem_filter, mem_Ioc] at h2
    exact absurd (h1.1.le.trans hwy) (not_le.mpr h2.1.1)
  have hLgy : ∀ p ∈ Lg, y < p := by
    intro p hp
    rw [hLg, mem_filter, mem_Ioc] at hp
    exact hp.1.1
  have hrest : ∀ p ∈ Pt t \ (Md ∪ Lg), p ≤ T := by
    intro p hp
    rw [Finset.mem_sdiff, Finset.mem_union, hPt, hMd, hLg, mem_filter, mem_filter, mem_filter,
      mem_Icc, mem_Ioc, mem_Ioc] at hp
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
    by_contra hT
    have hT' : T < p := not_le.mp hT
    apply h4
    by_cases hpy : p ≤ y
    · left
      exact ⟨⟨hT', hpy⟩, h3⟩
    · right
      exact ⟨⟨not_le.mp hpy, h2⟩, h3⟩
  have hJcard : ((Icc 1 y).filter fun j => ∀ p ∈ Pt t \ (Md ∪ Lg), j % p ≠ 0).card ≤
      1 + Nat.primeCounting y + Nat.primeCounting (Nat.sqrt y) * Nat.primeCounting (y / T) := by
    apply card_rough_le y T hT1 hyT3
    intro p hp hpT
    rw [Finset.mem_sdiff, Finset.mem_union, hPt, hMd, hLg, mem_filter, mem_filter, mem_filter,
      mem_Icc, mem_Ioc, mem_Ioc]
    refine ⟨⟨⟨hp.two_le, (hpT.trans hTy.le).trans hyz.le⟩, hp⟩, ?_⟩
    rintro (⟨⟨h1, _⟩, _⟩ | ⟨⟨h1, _⟩, _⟩)
    · exact absurd hpT (not_le.mpr h1)
    · exact absurd (hpT.trans hTy.le) (not_le.mpr h1)
  have hqM : ∏ p ∈ Md, (1 - 1 / (p : ℝ)) = PP y / PP T := by
    rw [PP_split T y hTy.le, hMd]
    field_simp [(PP_pos T).ne']
  have hmain := main_term (Pt t) Md Lg y T m₀ M ε hε hP hMdP hLgP hdisj hLgy hrest hm₀M hMy (by
    rw [hqM]
    calc (1 + ε) * ((((Icc 1 y).filter fun j => ∀ p ∈ Pt t \ (Md ∪ Lg), j % p ≠ 0).card : ℕ) :
          ℝ) * (PP y / PP T) ≤ (1 + ε) * (((1 + Nat.primeCounting y + Nat.primeCounting
            (Nat.sqrt y) * Nat.primeCounting (y / T) : ℕ) : ℝ)) * (PP y / PP T) := by
          apply mul_le_mul_of_nonneg_right _ (div_nonneg (PP_nonneg y) (PP_nonneg T))
          apply mul_le_mul_of_nonneg_left _ (by linarith only [hε])
          exact_mod_cast hJcard
      _ ≤ m₀ + 1 := hJB)
  obtain ⟨qt, hqt⟩ : ∃ qt : ℝ, qt = ∏ p ∈ Lg, (1 - 1 / (p : ℝ)) := ⟨_, rfl⟩
  obtain ⟨hL1, hL2⟩ := L_bounds Lg y hLgy hy1'
  rw [← hqt] at hL1 hL2
  have hPPz : PP z = PP y * qt := by
    rw [hqt, hLg]
    exact PP_split y z hyz.le
  have hPPzpos := PP_pos z
  have hqt0 : 0 < qt := by
    have h1 : qt = PP z / PP y := by
      rw [hPPz]
      field_simp
    rw [h1]
    positivity
  have hqy : (y : ℝ) < q := by exact_mod_cast (lt_trans hyz hzq)
  have hq1 : (1 : ℝ) - 1 / y ≤ 1 - 1 / q := by
    have : 1 / (q : ℝ) ≤ 1 / y := one_div_le_one_div_of_le (by linarith only [hyR]) hqy.le
    linarith only [this]
  have hzbound : PP z * (1 - 1 / (y : ℝ)) * Real.log t < 1 := by
    rw [hPPq] at hlogq
    have hpos : 0 < PP z * (1 - 1 / (q : ℝ)) := by
      have : 0 < 1 - 1 / (q : ℝ) := lt_of_lt_of_le hy1 hq1
      positivity
    have h1 : PP z * (1 - 1 / (q : ℝ)) * Real.log t < 1 := by
      have h5 := mul_lt_mul_of_pos_left hlogq hpos
      rwa [mul_inv_cancel₀ hpos.ne'] at h5
    have h2 : PP z * (1 - 1 / (y : ℝ)) * Real.log t ≤
        PP z * (1 - 1 / (q : ℝ)) * Real.log t := by
      apply mul_le_mul_of_nonneg_right _ hlogt.le
      exact mul_le_mul_of_nonneg_left hq1 hPPzpos.le
    linarith only [h1, h2]
  have hqtq : qt ≤ qbar := by
    rw [hqbar, le_div_iff₀ (by positivity)]
    have h1 : qt * (Real.log x * (1 - 1 / (y : ℝ)) * PP y) =
        PP z * (1 - 1 / (y : ℝ)) * Real.log x := by
      rw [hPPz]
      ring
    rw [h1]
    have h2 : PP z * (1 - 1 / (y : ℝ)) * Real.log x ≤
        PP z * (1 - 1 / (y : ℝ)) * Real.log t :=
      mul_le_mul_of_nonneg_left hlogxt (by positivity)
    linarith only [h2, hzbound]
  have hqtlow : 1 / Real.log (2 * x) ≤ qt := by
    have h1 : 1 / Real.log t ≤ PP z := by
      rw [div_le_iff₀ hlogt]
      have := (inv_le_iff_one_le_mul₀ hPPzpos).mp hzlog
      linarith only [this]
    have h2 : PP z ≤ qt := by
      rw [hPPz]
      calc PP y * qt ≤ 1 * qt := mul_le_mul_of_nonneg_right (PP_le_one y) hqt0.le
        _ = qt := one_mul _
    have h3 : 1 / Real.log (2 * x) ≤ 1 / Real.log t := one_div_le_one_div_of_le hlogt hlogt2
    linarith only [h1, h2, h3]
  have hlog2x : 0 < Real.log (2 * x) := lt_of_lt_of_le hlogt hlogt2
  have hqtLL : -Real.log qt ≤ Real.log (Real.log (2 * x)) := by
    rw [← Real.log_inv]
    apply Real.log_le_log (by positivity)
    rw [inv_le_comm₀ hqt0 hlog2x]
    rw [one_div] at hqtlow
    exact hqtlow
  have hgE : Real.exp (-(M * Vbar / (1 - Vbar))) / 4 ≤ gL Lg M :=
    core_gL Lg M (fun p hp => ⟨hMy.trans (hLgy p hp).le, hP0 p (hLgP hp)⟩) hM1 δ qt qbar
      (4 / ((y : ℝ) + 1)) (Real.log (Real.log (2 * x))) Vbar hδ0 hδ1 hqt0 hqtq hL1 hL2 hqtLL
      hVbar hVbar1 hC
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => by
    rw [hQ] at hp
    exact (mem_filter.mp hp).2
  have hQw : ∀ p, p.Prime → p < w → p ∈ Q := fun p hp hpw => by
    rw [hQ]
    exact mem_filter.mpr ⟨mem_range.mpr hpw, hp⟩
  obtain ⟨Mw, hMw⟩ : ∃ Mw : ℝ, Mw = ((y : ℝ) + 1) / (Real.log w / 2) + (w : ℝ) ^ 4 := ⟨_, rfl⟩
  have hMw0 : 0 ≤ Mw := by
    have h1 : (1 : ℝ) < w := by exact_mod_cast hw2
    have := Real.log_pos h1
    rw [hMw]
    positivity
  have htt := tail_term (Pt t) Q Lg y K Mw hP hQP hLgP hdisjQ hLgy hKy (fun a ha => by
    rw [hMw]
    exact surv_card_le w y hw2 Q hQp hQw a (fun p => mem_Om.mp ha p))
  rw [← hqt] at htt
  have htexp : qt ^ K * (Mw ^ K / K.factorial) ≤ Real.exp (-(K : ℝ)) := by
    apply tail_exp qt Mw K hqt0.le hMw0
    calc Real.exp 2 * (qt * Mw) ≤ Real.exp 2 * (qbar * Mw) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 2).le
          exact mul_le_mul_of_nonneg_right hqtq hMw0
      _ ≤ K := by
          rw [hMw]
          exact htail
  have hFl := F_lower (Pt t) (Icc 1 y) hP0 K hKodd
  have h4T : (0 : ℝ) < 4 ^ T := by positivity
  have hm1 : ε / (1 + ε) * (Real.exp (-(M * Vbar / (1 - Vbar))) / 4) / 4 ^ T ≤
      ε / (1 + ε) * gL Lg M / 4 ^ T := by
    apply div_le_div_of_nonneg_right _ h4T.le
    exact mul_le_mul_of_nonneg_left hgE (by positivity)
  linarith only [hFl, hmain, htt, htexp, hm1]

theorem core (x y K T w M m₀ : ℕ) (ε δ d Vbar : ℝ)
    (hx : 3 ≤ x) (hy2 : 2 ≤ y) (hyx : 2 * y ≤ x)
    (hlow : (PP (2 * y))⁻¹ ≤ Real.log x)
    (hup : ∀ m : ℕ, ((x : ℝ) - 1) / 2 ≤ m → Real.log (2 * x) < (PP m)⁻¹)
    (hT1 : 1 ≤ T) (hTy : T < y) (hyT3 : y ≤ T ^ 3)
    (hw2 : 2 ≤ w) (hwy : w ≤ y)
    (hKodd : Odd K) (hKy : K ≤ y)
    (hm₀M : m₀ ≤ M) (hMy : M ≤ y) (hM1 : 1 ≤ M)
    (hε : 0 < ε)
    (hJB : (1 + ε) * (((1 + Nat.primeCounting y +
      Nat.primeCounting (Nat.sqrt y) * Nat.primeCounting (y / T) : ℕ) : ℝ)) * (PP y / PP T) ≤
        m₀ + 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hVbar : 1 / (Real.log x * (1 - 1 / (y : ℝ)) * PP y) *
      Real.exp (4 / ((y : ℝ) + 1) + 5 * δ * Real.log (Real.log (2 * x)) + 1 / (M : ℝ)) ≤ Vbar)
    (hVbar1 : Vbar < 1)
    (hC : M * Vbar / (1 - Vbar) + Real.log 2 ≤ δ ^ 2 * ((1 - 3 * δ) * M *
      (-Real.log (1 / (Real.log x * (1 - 1 / (y : ℝ)) * PP y)) - 4 / ((y : ℝ) + 1)) - 1))
    (htail : Real.exp 2 * (1 / (Real.log x * (1 - 1 / (y : ℝ)) * PP y) *
      (((y : ℝ) + 1) / (Real.log w / 2) + (w : ℝ) ^ 4)) ≤ K)
    (hfinal : (x : ℝ) ^ d < x * (ε / (1 + ε) * (Real.exp (-(M * Vbar / (1 - Vbar))) / 4) / 4 ^ T -
      Real.exp (-(K : ℝ)))) :
    (x : ℝ) ^ d < ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ∑ S ∈ (Icc 1 y).powersetCard k,
      ∫ t in (x : ℝ)..(2 * (x : ℝ)), Qf (Pt t) S := by
  have hint := integral_assembly x y K (le_trans (by norm_num : 1 ≤ 3) hx)
    (ε / (1 + ε) * (Real.exp (-(M * Vbar / (1 - Vbar))) / 4) / 4 ^ T - Real.exp (-(K : ℝ)))
    (fun t ht => core_key x y K T w M m₀ ε δ Vbar hx hy2 hyx hlow hup hT1 hTy hyT3 hw2 hwy hKodd
      hKy hm₀M hMy hM1 hε hJB hδ0 hδ1 hVbar hVbar1 hC htail t ht)
  linarith only [hint, hfinal]

end GranvilleH1

end GDevCore

section GDevAsymp0

open Finset Filter Topology

namespace GranvilleH1

theorem exp_le_one_add_two_mul {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) :
    Real.exp a ≤ 1 + 2 * a := by
  have h := Real.add_one_le_exp (-a)
  have hpos : 0 < 1 - a := by linarith
  have hprod : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp a * (1 - a) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (show 1 - a ≤ Real.exp (-a) by linarith)
      (Real.exp_pos a).le
    linarith
  have h3 : Real.exp a ≤ 1 / (1 - a) := by rw [le_div_iff₀ hpos]; exact h2
  have h4 : 1 / (1 - a) ≤ 1 + 2 * a := by
    rw [div_le_iff₀ hpos]; nlinarith
  linarith

theorem poly_bound {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 100) :
    (1 + ε) ^ 3 * (1 + 2 * ε) * (1 + 3 * ε) * (1 + 14 * ε) ≤ 1 + 30 * ε := by
  have a1 : (1 + ε) ^ 3 ≤ 1 + 4 * ε := by
    have : ε ^ 2 ≤ ε / 100 := by nlinarith
    have : ε ^ 3 ≤ ε / 100 := by nlinarith
    nlinarith
  have a2 : (1 + 4 * ε) * (1 + 2 * ε) ≤ 1 + 7 * ε := by nlinarith
  have a3 : (1 + 7 * ε) * (1 + 3 * ε) ≤ 1 + 11 * ε := by nlinarith
  have a4 : (1 + 11 * ε) * (1 + 14 * ε) ≤ 1 + 30 * ε := by nlinarith
  have p1 : 0 ≤ 1 + 2 * ε := by linarith
  have p2 : 0 ≤ 1 + 3 * ε := by linarith
  have p3 : 0 ≤ 1 + 14 * ε := by linarith
  calc (1 + ε) ^ 3 * (1 + 2 * ε) * (1 + 3 * ε) * (1 + 14 * ε)
      ≤ (1 + 4 * ε) * (1 + 2 * ε) * (1 + 3 * ε) * (1 + 14 * ε) := by
        apply mul_le_mul_of_nonneg_right _ p3
        apply mul_le_mul_of_nonneg_right _ p2
        exact mul_le_mul_of_nonneg_right a1 p1
    _ ≤ (1 + 7 * ε) * (1 + 3 * ε) * (1 + 14 * ε) := by
        apply mul_le_mul_of_nonneg_right _ p3
        exact mul_le_mul_of_nonneg_right a2 p2
    _ ≤ (1 + 11 * ε) * (1 + 14 * ε) := mul_le_mul_of_nonneg_right a3 p3
    _ ≤ 1 + 30 * ε := a4

theorem inv_one_sub_sq_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 100) :
    1 / (1 - ε) ^ 2 ≤ 1 + 3 * ε := by
  have hpos : 0 < (1 - ε) ^ 2 := by
    have : 0 < 1 - ε := by linarith
    positivity
  rw [div_le_iff₀ hpos]
  have h2 : 0 ≤ ε * (1 - 5 * ε) := mul_nonneg h0 (by linarith)
  have h3 : 0 ≤ ε ^ 3 := pow_nonneg h0 3
  nlinarith

theorem primeCounting_scaled (n : ℕ) (hn : 2 ≤ n) (B LYr : ℝ) (hLY : 0 < LYr)
    (hnB : (n : ℝ) ≤ B) (hlog : LYr / 4 ≤ Real.log n) :
    (Nat.primeCounting n : ℝ) ≤ 28 * B / LYr := by
  have hps := primeCounting_le n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hB0 : 0 ≤ B := hn0.trans hnB
  calc (Nat.primeCounting n : ℝ) ≤ 7 * (n : ℝ) / Real.log n := hps
    _ ≤ 7 * B / (LYr / 4) :=
        div_le_div₀ (by positivity) (by linarith only [hnB]) (by positivity) hlog
    _ = 28 * B / LYr := by ring

theorem semiprime_bound (y T : ℕ) (ε c X : ℝ) (hε0 : 0 < ε) (hc0 : 0 < c) (hX : 0 < X)
    (hT : ε * X / 2 ≤ T) (hT2 : (T : ℝ) ^ 2 ≤ y) (hT1 : 1 ≤ T)
    (hY2 : (y : ℝ) ≤ 2 * c * X ^ 2) (hy16 : (16 : ℝ) ≤ y)
    (hLY : 4 * Real.log 2 ≤ Real.log y)
    (hA : 2 * Real.log y ≤ ε * y)
    (hB : 3136 * Real.sqrt (2 * c) / ε ^ 2 ≤ Real.log y) :
    ((1 + Nat.primeCounting (Nat.sqrt y) * Nat.primeCounting (y / T) : ℕ) : ℝ) ≤
      ε * y / Real.log y := by
  have hYpos : (0 : ℝ) < y := by linarith
  have hl2 := Real.log_pos one_lt_two
  have hLYpos : 0 < Real.log y := by linarith
  have hsY : 4 ≤ Real.sqrt (y : ℝ) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hy16
  have hs1 : (Nat.sqrt y : ℝ) ≤ Real.sqrt y := by
    rw [Real.le_sqrt (by positivity) hYpos.le]
    exact_mod_cast Nat.sqrt_le' y
  have hs2 : Real.sqrt y < (Nat.sqrt y : ℝ) + 1 := by
    have h := Nat.lt_succ_sqrt' y
    have h' : (y : ℝ) < ((Nat.sqrt y : ℝ) + 1) ^ 2 := by exact_mod_cast h
    rw [Real.sqrt_lt' (by positivity)]
    exact h'
  have hs3 : Real.sqrt y / 2 ≤ (Nat.sqrt y : ℝ) := by linarith
  have hs4 : 2 ≤ Nat.sqrt y := by
    have : (2 : ℝ) ≤ Nat.sqrt y := by linarith
    exact_mod_cast this
  have hlogs : Real.log y / 4 ≤ Real.log (Nat.sqrt y) := by
    have h1 : Real.log (Real.sqrt y / 2) ≤ Real.log (Nat.sqrt y) :=
      Real.log_le_log (by positivity) hs3
    have h2 : Real.log (Real.sqrt y / 2) = Real.log y / 2 - Real.log 2 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hYpos.le]
    linarith
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have hTsq : (T : ℝ) ≤ Real.sqrt y := by
    rw [Real.le_sqrt (by positivity) hYpos.le]
    exact hT2
  have hYT : Real.sqrt y ≤ (y : ℝ) / T := by
    rw [le_div_iff₀ hTpos]
    calc Real.sqrt y * T ≤ Real.sqrt y * Real.sqrt y :=
          mul_le_mul_of_nonneg_left hTsq (Real.sqrt_nonneg _)
      _ = y := Real.mul_self_sqrt hYpos.le
  have hr1 : ((y / T : ℕ) : ℝ) ≤ (y : ℝ) / T := Nat.cast_div_le
  have hr2 : (y : ℝ) / T < ((y / T : ℕ) : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one ((y : ℝ) / T)
    rwa [Nat.floor_div_eq_div] at h
  have hr3 : Real.sqrt y / 2 ≤ ((y / T : ℕ) : ℝ) := by linarith
  have hr4 : 2 ≤ y / T := by
    have : (2 : ℝ) ≤ ((y / T : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hlogr : Real.log y / 4 ≤ Real.log ((y / T : ℕ) : ℝ) := by
    have h1 : Real.log (Real.sqrt y / 2) ≤ Real.log ((y / T : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hr3
    have h2 : Real.log (Real.sqrt y / 2) = Real.log y / 2 - Real.log 2 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hYpos.le]
    linarith
  have h1 : (Nat.primeCounting (Nat.sqrt y) : ℝ) ≤ 28 * Real.sqrt y / Real.log y :=
    primeCounting_scaled (Nat.sqrt y) hs4 (Real.sqrt y) (Real.log y) hLYpos hs1 hlogs
  have h2 : (Nat.primeCounting (y / T) : ℝ) ≤ 28 * ((y : ℝ) / T) / Real.log y :=
    primeCounting_scaled (y / T) hr4 ((y : ℝ) / T) (Real.log y) hLYpos hr1 hlogr
  have hsqY : Real.sqrt y ≤ Real.sqrt (2 * c) * X := by
    have e : Real.sqrt (2 * c * X ^ 2) = Real.sqrt (2 * c) * X := by
      rw [Real.sqrt_mul' _ (sq_nonneg X), Real.sqrt_sq hX.le]
    rw [← e]
    exact Real.sqrt_le_sqrt hY2
  have hsqT : Real.sqrt y / T ≤ 2 * Real.sqrt (2 * c) / ε := by
    rw [div_le_div_iff₀ hTpos hε0]
    have h3 := mul_le_mul_of_nonneg_left hT (show 0 ≤ 2 * Real.sqrt (2 * c) by positivity)
    have h4 : Real.sqrt y * ε ≤ Real.sqrt (2 * c) * X * ε :=
      mul_le_mul_of_nonneg_right hsqY hε0.le
    nlinarith
  have hprod : (Nat.primeCounting (Nat.sqrt y) : ℝ) * Nat.primeCounting (y / T) ≤
      (1568 * Real.sqrt (2 * c) / ε) * ((y : ℝ) / Real.log y ^ 2) := by
    calc (Nat.primeCounting (Nat.sqrt y) : ℝ) * Nat.primeCounting (y / T) ≤
        (28 * Real.sqrt y / Real.log y) * (28 * ((y : ℝ) / T) / Real.log y) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = 784 * (Real.sqrt y / T) * ((y : ℝ) / Real.log y ^ 2) := by ring
      _ ≤ 784 * (2 * Real.sqrt (2 * c) / ε) * ((y : ℝ) / Real.log y ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hsqT (by norm_num)
      _ = (1568 * Real.sqrt (2 * c) / ε) * ((y : ℝ) / Real.log y ^ 2) := by ring
  have hfin1 : (1568 * Real.sqrt (2 * c) / ε) * ((y : ℝ) / Real.log y ^ 2) ≤
      ε / 2 * ((y : ℝ) / Real.log y) := by
    have h5 : 1568 * Real.sqrt (2 * c) / ε ≤ ε / 2 * Real.log y := by
      rw [div_le_iff₀ hε0]
      have h6 := hB
      rw [div_le_iff₀ (by positivity)] at h6
      nlinarith
    calc (1568 * Real.sqrt (2 * c) / ε) * ((y : ℝ) / Real.log y ^ 2) ≤
        (ε / 2 * Real.log y) * ((y : ℝ) / Real.log y ^ 2) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = ε / 2 * ((y : ℝ) / Real.log y) := by field_simp
  have hfin2 : (1 : ℝ) ≤ ε / 2 * ((y : ℝ) / Real.log y) := by
    rw [mul_div_assoc', le_div_iff₀ hLYpos]
    linarith
  push_cast
  calc 1 + (Nat.primeCounting (Nat.sqrt y) : ℝ) * Nat.primeCounting (y / T) ≤
      ε / 2 * ((y : ℝ) / Real.log y) + ε / 2 * ((y : ℝ) / Real.log y) := by linarith
    _ = ε * y / Real.log y := by ring

end GranvilleH1

end GDevAsymp0

section GDevDA

open Finset Filter Topology

namespace GranvilleH1

theorem exp_two_le : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith [Real.exp_pos 1]

theorem ratio_cancel (p t z : ℝ) (hp : p ≠ 0) : p / t * (1 / (z * p)) = 1 / (z * t) := by
  have e : p / t * (1 / (z * p)) = p / (p * (z * t)) := by ring
  rw [e, ← div_div, div_self hp]

theorem dis_y (c ε X : ℝ) (y : ℕ) (hc0 : 0 < c) (hε0 : 0 < ε) (hX1 : 100 ≤ X)
    (hY1 : c * (Real.log 2 + X) ^ 2 ≤ (y : ℝ))
    (hY2 : (y : ℝ) < c * (Real.log 2 + X) ^ 2 + 1)
    (hX3 : (2 * Real.log 2 + Real.log 2 ^ 2 + 1 / c + 1) / ε ≤ X)
    (hX14 : 64 / c ≤ X) :
    c * X ^ 2 ≤ (y : ℝ) ∧ (y : ℝ) ≤ (1 + ε) * c * X ^ 2 ∧ 64 ≤ c * X ∧ 64 * X ≤ (y : ℝ) := by
  have hX0 : 0 < X := by linarith
  have hL2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hYlow : c * X ^ 2 ≤ (y : ℝ) := by
    have h1 : X ^ 2 ≤ (Real.log 2 + X) ^ 2 := by
      nlinarith [mul_pos hL2 hX0, sq_nonneg (Real.log 2)]
    have h2 := mul_le_mul_of_nonneg_left h1 hc0.le
    linarith
  have hcX : 64 ≤ c * X := by
    have := (div_le_iff₀ hc0).mp hX14
    linarith
  have hYup : (y : ℝ) ≤ (1 + ε) * c * X ^ 2 := by
    have hk : 2 * Real.log 2 + Real.log 2 ^ 2 + 1 / c + 1 ≤ ε * X := by
      have := (div_le_iff₀ hε0).mp hX3
      linarith
    have s1 : c * (2 * Real.log 2 * X + Real.log 2 ^ 2) + 1 ≤
        (c * (2 * Real.log 2 + Real.log 2 ^ 2) + 1) * X := by
      have h3 : 0 ≤ c * Real.log 2 ^ 2 * (X - 1) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith
    have s2 : c * (2 * Real.log 2 + Real.log 2 ^ 2) + 1 ≤ ε * c * X := by
      have h3 := mul_le_mul_of_nonneg_left hk hc0.le
      have e : c * (1 / c) = 1 := mul_one_div_cancel hc0.ne'
      nlinarith
    have s3 : (c * (2 * Real.log 2 + Real.log 2 ^ 2) + 1) * X ≤ ε * c * X * X :=
      mul_le_mul_of_nonneg_right s2 hX0.le
    have e2 : c * (Real.log 2 + X) ^ 2 + 1 =
        c * X ^ 2 + (c * (2 * Real.log 2 * X + Real.log 2 ^ 2) + 1) := by ring
    nlinarith
  refine ⟨hYlow, hYup, hcX, ?_⟩
  have h1 : 64 * X ≤ c * X * X := mul_le_mul_of_nonneg_right hcX hX0.le
  nlinarith

theorem dis_logs (c X : ℝ) (y : ℕ) (hc0 : 0 < c) (hX1 : 100 ≤ X) (hX5 : 24 * c + 1 ≤ X)
    (hY64 : 64 * X ≤ (y : ℝ)) (hY2c : (y : ℝ) ≤ 2 * c * X ^ 2) :
    Real.log X ≤ Real.log (y : ℝ) ∧ Real.log (y : ℝ) ≤ 3 * Real.log X ∧
    Real.log X ≤ Real.log (Real.log 2 + X) ∧ Real.log (Real.log 2 + X) ≤ 2 * Real.log X := by
  have hX0 : 0 < X := by linarith
  have hL2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL2le : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hYpos : (0 : ℝ) < y := by linarith
  refine ⟨Real.log_le_log hX0 (by linarith), ?_, Real.log_le_log hX0 (by linarith), ?_⟩
  · have h1 : (y : ℝ) ≤ X ^ 3 := by
      have h2 : 2 * c ≤ X := by linarith only [hc0, hX5]
      have h3 : 2 * c * X ^ 2 ≤ X * X ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg X)
      have e : X * X ^ 2 = X ^ 3 := by ring
      linarith
    have h2 : Real.log (y : ℝ) ≤ Real.log (X ^ 3) := Real.log_le_log hYpos h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  · have h1 : Real.log 2 + X ≤ X ^ 2 := by nlinarith
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith

theorem dis_T (c ε X : ℝ) (N₀ y T : ℕ) (hT : T = ⌊ε * X⌋₊) (hc0 : 0 < c) (hε0 : 0 < ε)
    (hε2 : ε ≤ c) (hε3 : ε ≤ 1 / 100) (hX1 : 100 ≤ X)
    (hεX : (N₀ : ℝ) + 2 ≤ ε * X)
    (hYlow : c * X ^ 2 ≤ (y : ℝ)) (hY64 : 64 * X ≤ (y : ℝ)) (hY2c : (y : ℝ) ≤ 2 * c * X ^ 2)
    (hX4 : 16 * c / ε ^ 3 ≤ X) :
    (T : ℝ) ≤ ε * X ∧ ε * X / 2 ≤ (T : ℝ) ∧ N₀ ≤ T ∧ 2 ≤ T ∧ (T : ℝ) ^ 2 ≤ y ∧ T < y ∧
      y ≤ T ^ 3 := by
  have hX0 : 0 < X := by linarith
  have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have hTle : (T : ℝ) ≤ ε * X := by
    rw [hT]
    exact Nat.floor_le (by positivity)
  have hTgt : ε * X - 1 < (T : ℝ) := by
    have := Nat.lt_floor_add_one (ε * X)
    rw [hT]
    linarith
  have hThalf : ε * X / 2 ≤ (T : ℝ) := by linarith
  have hTN₀ : N₀ ≤ T := by
    have : (N₀ : ℝ) ≤ T := by linarith
    exact_mod_cast this
  have hT2 : 2 ≤ T := by
    have h1 : (1 : ℝ) < T := by linarith
    have h2 : 1 < T := by exact_mod_cast h1
    omega
  have hTsq : (T : ℝ) ^ 2 ≤ y := by
    have h1 : (T : ℝ) ^ 2 ≤ (ε * X) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hTle 2
    have h2 : ε ^ 2 ≤ c := by nlinarith [mul_nonneg hε0.le (sub_nonneg.mpr hε3)]
    have h3 : ε ^ 2 * X ^ 2 ≤ c * X ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg X)
    have e : (ε * X) ^ 2 = ε ^ 2 * X ^ 2 := by ring
    linarith
  have hTy : T < y := by
    have h1 : ε * X ≤ 1 / 100 * X := mul_le_mul_of_nonneg_right hε3 hX0.le
    have : (T : ℝ) < y := by linarith
    exact_mod_cast this
  have hyT3 : y ≤ T ^ 3 := by
    have h1 : (ε * X / 2) ^ 3 ≤ (T : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hThalf 3
    have h2 : 16 * c ≤ ε ^ 3 * X := by
      have := (div_le_iff₀ (by positivity)).mp hX4
      linarith
    have h3 : 16 * c * X ^ 2 ≤ ε ^ 3 * X * X ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg X)
    have e : (ε * X / 2) ^ 3 = ε ^ 3 * X * X ^ 2 / 8 := by ring
    have : (y : ℝ) ≤ (T : ℝ) ^ 3 := by linarith
    exact_mod_cast this
  exact ⟨hTle, hThalf, hTN₀, hT2, hTsq, hTy, hyT3⟩

theorem dis_w (y w : ℕ) (hw : w = ⌊(y : ℝ) ^ ((1 : ℝ) / 5)⌋₊) (hYbig : (6400 : ℝ) ≤ y)
    (hLY : 10 ≤ Real.log (y : ℝ)) :
    2 ≤ w ∧ w ≤ y ∧ 0 < Real.log w ∧
    ((y : ℝ) + 1) / (Real.log w / 2) + (w : ℝ) ^ 4 ≤ 45 * y / Real.log (y : ℝ) := by
  have hYpos : (0 : ℝ) < y := by linarith
  have hLYpos : 0 < Real.log (y : ℝ) := by linarith
  have hL2le : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (y : ℝ) ^ ((1 : ℝ) / 5) := ⟨_, rfl⟩
  rw [← ha] at hw
  have hrp : 0 < a := by
    rw [ha]
    exact Real.rpow_pos_of_pos hYpos _
  have hY15 : 2 ≤ a := by
    have h32 : (32 : ℝ) ^ ((1 : ℝ) / 5) = 2 := by
      rw [show (32 : ℝ) = 2 ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [ha, ← h32]
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have ha5 : a ^ 5 = y := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
    norm_num
  have haLY : Real.log a = 1 / 5 * Real.log (y : ℝ) := by
    rw [ha, Real.log_rpow hYpos]
  have hLYa : Real.log (y : ℝ) ≤ 5 * a := by
    have h4 : Real.log (y : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 5) / (1 / 5) :=
      Real.log_le_rpow_div hYpos.le (by norm_num)
    rw [← ha] at h4
    have e : a / (1 / 5) = 5 * a := by ring
    linarith
  have hw2 : 2 ≤ w := by
    rw [hw]
    exact Nat.le_floor (by exact_mod_cast hY15)
  have hwY : (w : ℝ) ≤ a := by
    rw [hw]
    exact Nat.floor_le hrp.le
  have hwy : w ≤ y := by
    have h1 : a ≤ (y : ℝ) := by
      have h2 : a * 1 ≤ a * a ^ 4 := by
        apply mul_le_mul_of_nonneg_left _ hrp.le
        exact one_le_pow₀ (by linarith)
      have e : a * a ^ 4 = a ^ 5 := by ring
      linarith
    exact_mod_cast hwY.trans h1
  have hw1R : (1 : ℝ) < w := by exact_mod_cast hw2
  have hlogw0 : 0 < Real.log w := Real.log_pos hw1R
  have hlogw : Real.log (y : ℝ) / 10 ≤ Real.log w := by
    have hw1 : a / 2 ≤ w := by
      have := Nat.lt_floor_add_one a
      rw [← hw] at this
      linarith
    have h1 : Real.log (a / 2) ≤ Real.log w := Real.log_le_log (by linarith) hw1
    rw [Real.log_div hrp.ne' (by norm_num), haLY] at h1
    linarith
  have hMw1 : ((y : ℝ) + 1) / (Real.log w / 2) ≤ 40 * y / Real.log (y : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) hLYpos]
    have h1 : (y : ℝ) * (Real.log (y : ℝ) / 10) ≤ y * Real.log w :=
      mul_le_mul_of_nonneg_left hlogw hYpos.le
    have h2 : 1 * Real.log (y : ℝ) ≤ y * Real.log (y : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hLYpos.le
    nlinarith
  have hMw2 : (w : ℝ) ^ 4 ≤ 5 * y / Real.log (y : ℝ) := by
    have h3 : (w : ℝ) ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hwY 4
    rw [le_div_iff₀ hLYpos]
    have h6 : a ^ 4 * Real.log (y : ℝ) ≤ a ^ 4 * (5 * a) :=
      mul_le_mul_of_nonneg_left hLYa (by positivity)
    have h7 : a ^ 4 * (5 * a) = 5 * y := by
      rw [← ha5]
      ring
    have h8 : (w : ℝ) ^ 4 * Real.log (y : ℝ) ≤ a ^ 4 * Real.log (y : ℝ) :=
      mul_le_mul_of_nonneg_right h3 hLYpos.le
    linarith
  refine ⟨hw2, hwy, hlogw0, ?_⟩
  have e : 45 * (y : ℝ) / Real.log (y : ℝ) =
      40 * y / Real.log (y : ℝ) + 5 * y / Real.log (y : ℝ) := by ring
  linarith

theorem dis_K (X : ℝ) (D y K : ℕ) (hK : K = 2 * ⌈(D : ℝ) * (y : ℝ) / X⌉₊ + 1)
    (hX0 : 0 < X) (hX2 : 4 * (D : ℝ) ≤ X) (hYbig : (6400 : ℝ) ≤ y) :
    Odd K ∧ 2 * ((D : ℝ) * y / X) ≤ K ∧ K ≤ y := by
  have hYpos : (0 : ℝ) < y := by linarith
  have h0 : 0 ≤ (D : ℝ) * y / X := by positivity
  have hKge : 2 * ((D : ℝ) * y / X) ≤ K := by
    rw [hK]
    push_cast
    have := Nat.le_ceil ((D : ℝ) * y / X)
    linarith
  have hKle : (K : ℝ) ≤ 2 * ((D : ℝ) * y / X) + 3 := by
    rw [hK]
    push_cast
    have := Nat.ceil_lt_add_one h0
    linarith
  refine ⟨by rw [hK]; exact odd_two_mul_add_one _, hKge, ?_⟩
  have h1 : (D : ℝ) * y / X ≤ y / 4 := by
    rw [div_le_div_iff₀ hX0 (by norm_num)]
    have := mul_le_mul_of_nonneg_right hX2 hYpos.le
    linarith
  have : (K : ℝ) ≤ y := by linarith
  exact_mod_cast this

theorem dis_K2 (c X Dr Y Kr : ℝ) (hX0 : 0 < X) (hD0 : 0 ≤ Dr) (hDc : 1 ≤ Dr * c)
    (hYlow : c * X ^ 2 ≤ Y) (hKge : 2 * (Dr * Y / X) ≤ Kr) : 2 * X ≤ Kr := by
  have h1 : Dr * c * X ≤ Dr * Y / X := by
    rw [le_div_iff₀ hX0]
    have := mul_le_mul_of_nonneg_left hYlow hD0
    nlinarith
  have h2 : 1 * X ≤ Dr * c * X := mul_le_mul_of_nonneg_right hDc hX0.le
  linarith

theorem dis_2y (c X : ℝ) (x y : ℕ) (hX0 : 0 < X) (hexpX : Real.exp X = x)
    (hX5 : 24 * c + 1 ≤ X) (hY2c : (y : ℝ) ≤ 2 * c * X ^ 2) : 2 * y ≤ x := by
  have h4 : X ^ 3 / 6 ≤ Real.exp X := by
    have := Real.pow_div_factorial_le_exp X hX0.le 3
    norm_num [Nat.factorial] at this
    linarith
  rw [hexpX] at h4
  have h5 : 24 * c * X ^ 2 ≤ X * X ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg X)
  have e : X * X ^ 2 = X ^ 3 := by ring
  have h3 : 2 * (y : ℝ) ≤ x := by linarith
  exact_mod_cast h3

theorem dis_M (c X : ℝ) (y M₁ : ℕ) (hM₁ : M₁ = ⌈X * Real.sqrt X⌉₊) (hc0 : 0 < c)
    (hX1 : 100 ≤ X) (hX10 : 1 / c ^ 2 ≤ X) (hYlow : c * X ^ 2 ≤ (y : ℝ)) :
    M₁ ≤ y ∧ X ≤ (M₁ : ℝ) ∧ (M₁ : ℝ) ≤ 2 * X * Real.sqrt X := by
  have hX0 : 0 < X := by linarith
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hsXX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
  have hs1 : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
  have hge : X * Real.sqrt X ≤ (M₁ : ℝ) := by
    rw [hM₁]
    exact Nat.le_ceil _
  have hlt : (M₁ : ℝ) < X * Real.sqrt X + 1 := by
    rw [hM₁]
    exact Nat.ceil_lt_add_one (by positivity)
  have h1 : 1 ≤ c * Real.sqrt X := by
    have h2 : 1 / c ≤ Real.sqrt X := by
      rw [Real.le_sqrt (by positivity) hX0.le, div_pow, one_pow]
      exact hX10
    have := (div_le_iff₀ hc0).mp h2
    linarith
  have h3 : X * Real.sqrt X ≤ c * X ^ 2 := by
    have h4 : X * Real.sqrt X * 1 ≤ X * Real.sqrt X * (c * Real.sqrt X) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : X * Real.sqrt X * (c * Real.sqrt X) = c * X * (Real.sqrt X * Real.sqrt X) := by
      ring
    rw [e, hsXX] at h4
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hM₁]
    exact Nat.ceil_le.mpr (by linarith)
  · have : X * 1 ≤ X * Real.sqrt X := mul_le_mul_of_nonneg_left hs1 hX0.le
    linarith
  · have : 1 * 1 ≤ X * Real.sqrt X := mul_le_mul (by linarith) hs1 (by norm_num) hX0.le
    linarith

theorem dis_delta (ε X δ : ℝ) (hδ : δ = ε / Real.log (Real.log 2 + X)) (hε0 : 0 < ε)
    (hε3 : ε ≤ 1 / 100) (hu1 : 10 ≤ Real.log X)
    (hlX2a : Real.log X ≤ Real.log (Real.log 2 + X))
    (hlX2b : Real.log (Real.log 2 + X) ≤ 2 * Real.log X) :
    0 < δ ∧ δ ≤ 1 / 10 ∧ δ * Real.log (Real.log 2 + X) = ε ∧
      ε ^ 2 / (4 * Real.log X ^ 2) ≤ δ ^ 2 := by
  have hu0 : 0 < Real.log X := by linarith
  have hl : 0 < Real.log (Real.log 2 + X) := by linarith
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  refine ⟨hδ0, ?_, ?_, ?_⟩
  · rw [hδ, div_le_iff₀ hl]
    linarith
  · rw [hδ]
    exact div_mul_cancel₀ ε hl.ne'
  · have h1 : ε / (2 * Real.log X) ≤ δ := by
      rw [hδ]
      exact div_le_div_of_nonneg_left hε0.le hl hlX2b
    have h2 : (ε / (2 * Real.log X)) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have e : (ε / (2 * Real.log X)) ^ 2 = ε ^ 2 / (4 * Real.log X ^ 2) := by ring
    linarith

theorem dis_qbar (G X a Py LY u qbar : ℝ) (hq : qbar = 1 / (X * a * Py))
    (hG0 : 0 < G) (hG2 : G ≤ 2) (hX0 : 0 < X) (ha : 1 / 2 ≤ a) (hLY : 0 < LY)
    (hLY3u : LY ≤ 3 * u) (hPy : 1 / (2 * G * LY) ≤ Py) :
    0 < qbar ∧ qbar ≤ 4 * G * LY / X ∧ qbar ≤ 24 * u / X := by
  have hPy0 : 0 < Py := lt_of_lt_of_le (by positivity) hPy
  have ha0 : 0 < a := by linarith
  have hq0 : 0 < qbar := by
    rw [hq]
    positivity
  have h1 : X / (4 * G * LY) ≤ X * a * Py := by
    calc X / (4 * G * LY) = X * (1 / 2) * (1 / (2 * G * LY)) := by ring
      _ ≤ X * a * Py :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha hX0.le) hPy (by positivity) (by positivity)
  have h2 : qbar ≤ 4 * G * LY / X := by
    have e : 4 * G * LY / X = 1 / (X / (4 * G * LY)) := (one_div_div _ _).symm
    rw [hq, e]
    exact one_div_le_one_div_of_le (by positivity) h1
  refine ⟨hq0, h2, h2.trans ?_⟩
  have h3 : G * LY ≤ 2 * (3 * u) := mul_le_mul hG2 hLY3u hLY.le (by norm_num)
  exact div_le_div_of_nonneg_right (by linarith) hX0.le

theorem dis_Vbar (ε X u δ lX Y Mr qbar Vbar : ℝ)
    (hV : Vbar = qbar * Real.exp (4 / (Y + 1) + 5 * δ * lX + 1 / Mr))
    (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 100) (hX0 : 0 < X) (hu1 : 10 ≤ u) (hu3 : 200 * u ≤ ε * X)
    (hδlog : δ * lX = ε) (hY : 4 ≤ ε * Y) (hY0 : 0 < Y)
    (hM : 1 ≤ ε * Mr) (hM0 : 0 < Mr)
    (hq0 : 0 < qbar) (hqu : qbar ≤ 24 * u / X) :
    0 < Vbar ∧ Vbar ≤ qbar * (1 + 14 * ε) ∧ Vbar ≤ 2 * qbar ∧ Vbar ≤ ε / 2 ∧
      1 ≤ -Real.log qbar - 4 / (Y + 1) := by
  have h1 : 4 / (Y + 1) ≤ ε := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h4 : 1 / Mr ≤ ε := by
    rw [div_le_iff₀ hM0]
    linarith
  have h5 : 5 * δ * lX = 5 * ε := by rw [mul_assoc, hδlog]
  have hexp7 : Real.exp (4 / (Y + 1) + 5 * δ * lX + 1 / Mr) ≤ 1 + 14 * ε := by
    rw [h5]
    have h6 : 4 / (Y + 1) + 5 * ε + 1 / Mr ≤ 7 * ε := by linarith
    have h7 : 0 ≤ 4 / (Y + 1) + 5 * ε + 1 / Mr := by positivity
    calc Real.exp (4 / (Y + 1) + 5 * ε + 1 / Mr) ≤ Real.exp (7 * ε) := Real.exp_le_exp.mpr h6
      _ ≤ 1 + 2 * (7 * ε) := exp_le_one_add_two_mul (by positivity) (by linarith)
      _ = 1 + 14 * ε := by ring
  have hVq : Vbar ≤ qbar * (1 + 14 * ε) := by
    rw [hV]
    exact mul_le_mul_of_nonneg_left hexp7 hq0.le
  have hV0 : 0 < Vbar := by
    rw [hV]
    positivity
  have hV2 : Vbar ≤ 2 * qbar := by
    have : qbar * (1 + 14 * ε) ≤ qbar * 2 := mul_le_mul_of_nonneg_left (by linarith) hq0.le
    linarith
  have hVε : Vbar ≤ ε / 2 := by
    have h1 : 48 * u / X ≤ ε / 2 := by
      rw [div_le_iff₀ hX0]
      linarith
    have h2 : 2 * qbar ≤ 48 * u / X := by
      have e : 48 * u / X = 2 * (24 * u / X) := by ring
      linarith
    linarith
  have hqe : qbar ≤ Real.exp (-2) := by
    have h1 : 24 * u / X ≤ 1 / 8 := by
      rw [div_le_iff₀ hX0]
      have := mul_le_mul_of_nonneg_right hε3 hX0.le
      linarith
    have h2 : 1 / 8 ≤ Real.exp (-2) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos 2) exp_two_le
    linarith
  have hlogq : Real.log qbar ≤ -2 := by
    have := Real.log_le_log hq0 hqe
    rwa [Real.log_exp] at this
  have h2 : 4 / (Y + 1) ≤ 1 := by linarith
  exact ⟨hV0, hVq, hV2, hVε, by linarith⟩

theorem dis_C (ε X u δ Mr qbar Vbar Lq : ℝ) (hX0 : 0 < X) (hu1 : 10 ≤ u)
    (hu5 : 2304 * u ^ 2 ≤ ε ^ 2 * X) (hu6 : 1700 * u ^ 3 ≤ ε ^ 2 * X)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hδsq : ε ^ 2 / (4 * u ^ 2) ≤ δ ^ 2)
    (hMX : X ≤ Mr) (hV0 : 0 < Vbar) (hVh : Vbar ≤ 1 / 2) (hV2 : Vbar ≤ 2 * qbar)
    (hqu : qbar ≤ 24 * u / X) (hLmin : 1 ≤ Lq) :
    Mr * Vbar / (1 - Vbar) + Real.log 2 ≤ δ ^ 2 * ((1 - 3 * δ) * Mr * Lq - 1) := by
  have hu0 : 0 < u := by linarith
  have hMpos : 0 < Mr := by linarith
  have hL2le : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h1 : Mr * Vbar / (1 - Vbar) ≤ 2 * (Mr * Vbar) := by
    rw [div_le_iff₀ (by linarith)]
    have h0 : 0 ≤ Mr * Vbar := by positivity
    have h00 : Mr * Vbar * Vbar ≤ Mr * Vbar * (1 / 2) := mul_le_mul_of_nonneg_left hVh h0
    linarith
  have h2 : 0.7 * Mr ≤ (1 - 3 * δ) * Mr * Lq := by
    have h3 : (0.7 : ℝ) ≤ 1 - 3 * δ := by linarith
    have h4 : (0.7 : ℝ) * Mr ≤ (1 - 3 * δ) * Mr := mul_le_mul_of_nonneg_right h3 hMpos.le
    have h5 : (1 - 3 * δ) * Mr * 1 ≤ (1 - 3 * δ) * Mr * Lq :=
      mul_le_mul_of_nonneg_left hLmin (mul_nonneg (by linarith) hMpos.le)
    linarith
  have h6 : 2 * Vbar ≤ 0.35 * δ ^ 2 := by
    have h7 : 2 * Vbar ≤ 96 * u / X := by
      have e : 96 * u / X = 4 * (24 * u / X) := by ring
      linarith
    have h8 : 96 * u / X ≤ 0.35 * (ε ^ 2 / (4 * u ^ 2)) := by
      rw [div_le_iff₀ hX0]
      rw [show 0.35 * (ε ^ 2 / (4 * u ^ 2)) * X = 0.35 * (ε ^ 2 * X) / (4 * u ^ 2) by ring]
      rw [le_div_iff₀ (by positivity)]
      linarith [pow_pos hu0 3]
    linarith
  have h10 : Real.log 2 + δ ^ 2 ≤ 0.35 * δ ^ 2 * Mr := by
    have h13 : 2 ≤ 0.35 * (ε ^ 2 / (4 * u ^ 2)) * X := by
      rw [show 0.35 * (ε ^ 2 / (4 * u ^ 2)) * X = 0.35 * (ε ^ 2 * X) / (4 * u ^ 2) by ring]
      rw [le_div_iff₀ (by positivity)]
      linarith [pow_pos hu0 2]
    have h12 : 0.35 * (ε ^ 2 / (4 * u ^ 2)) * X ≤ 0.35 * (ε ^ 2 / (4 * u ^ 2)) * Mr :=
      mul_le_mul_of_nonneg_left hMX (by positivity)
    have h14 : 0.35 * (ε ^ 2 / (4 * u ^ 2)) * Mr ≤ 0.35 * δ ^ 2 * Mr :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδsq (by norm_num)) hMpos.le
    have h15 : δ ^ 2 ≤ 1 / 100 := by
      have h := mul_le_mul hδ1 hδ1 hδ0.le (by norm_num : (0 : ℝ) ≤ 1 / 10)
      have e : δ ^ 2 = δ * δ := sq δ
      linarith
    linarith
  have h16 : 2 * (Mr * Vbar) ≤ 0.35 * δ ^ 2 * Mr := by
    have := mul_le_mul_of_nonneg_left h6 hMpos.le
    linarith
  have h17 : δ ^ 2 * (0.7 * Mr - 1) ≤ δ ^ 2 * ((1 - 3 * δ) * Mr * Lq - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

theorem dis_tail (G X LY Y Dr Kr qbar Mw : ℝ) (hG0 : 0 < G) (hG2 : G ≤ 2) (hX0 : 0 < X)
    (hLY : 0 < LY) (hY0 : 0 < Y) (hD1 : 1500 ≤ Dr) (hq0 : 0 < qbar)
    (hqLY : qbar ≤ 4 * G * LY / X) (hMw0 : 0 ≤ Mw) (hMw : Mw ≤ 45 * Y / LY)
    (hKge : 2 * (Dr * Y / X) ≤ Kr) :
    Real.exp 2 * (qbar * Mw) ≤ Kr := by
  have h1 : qbar * Mw ≤ (4 * G * LY / X) * (45 * Y / LY) :=
    mul_le_mul hqLY hMw hMw0 (by positivity)
  have h2 : (4 * G * LY / X) * (45 * Y / LY) = 180 * G * Y / X := by
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have h3 : 180 * G * Y / X ≤ 360 * Y / X := by
    apply div_le_div_of_nonneg_right _ hX0.le
    have := mul_le_mul_of_nonneg_right hG2 hY0.le
    linarith
  have h4 : 8 * (360 * Y / X) ≤ 2 * (Dr * Y / X) := by
    have h5 : 1440 * Y ≤ Dr * Y := mul_le_mul_of_nonneg_right (by linarith) hY0.le
    have h6 : 1440 * Y / X ≤ Dr * Y / X := div_le_div_of_nonneg_right h5 hX0.le
    have e : 8 * (360 * Y / X) = 2 * (1440 * Y / X) := by ring
    linarith
  have h7 : qbar * Mw ≤ 360 * Y / X := by
    rw [h2] at h1
    linarith
  have h8 : Real.exp 2 * (qbar * Mw) ≤ 8 * (360 * Y / X) :=
    mul_le_mul exp_two_le h7 (mul_nonneg hq0.le hMw0) (by norm_num)
  linarith

theorem dis_M1q (ε X u qbar M1r : ℝ) (hε0 : 0 < ε) (hX0 : 0 < X)
    (hu5 : 2304 * u ^ 2 ≤ ε ^ 2 * X) (hq0 : 0 < qbar) (hqu : qbar ≤ 24 * u / X)
    (hM1 : M1r ≤ 2 * X * Real.sqrt X) : M1r * qbar ≤ ε * X := by
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hsXX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
  have h6 : M1r * qbar ≤ 2 * X * Real.sqrt X * (24 * u / X) :=
    mul_le_mul hM1 hqu hq0.le (by positivity)
  have h7 : 2 * X * Real.sqrt X * (24 * u / X) = 48 * u * Real.sqrt X := by
    rw [mul_div_assoc', div_eq_iff hX0.ne']
    ring
  have h9 : 48 * u ≤ ε * Real.sqrt X := by
    by_contra hcon
    have h10 : (ε * Real.sqrt X) ^ 2 < (48 * u) ^ 2 :=
      pow_lt_pow_left₀ (not_le.mp hcon) (by positivity) (by norm_num)
    have e : (ε * Real.sqrt X) ^ 2 = ε ^ 2 * X := by
      rw [mul_pow, Real.sq_sqrt hX0.le]
    rw [e] at h10
    nlinarith
  have h8 : 48 * u * Real.sqrt X ≤ ε * Real.sqrt X * Real.sqrt X :=
    mul_le_mul_of_nonneg_right h9 hsX.le
  rw [mul_assoc ε, hsXX] at h8
  linarith

end GranvilleH1

end GDevDA

section GDevDB

open Finset Filter Topology

namespace GranvilleH1

theorem dis_PP (ε G : ℝ) (N₀ : ℕ) (hG : Real.exp (-Real.eulerMascheroniConstant) = 1 / G)
    (hG0 : 0 < G) (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 100)
    (hN₀ : ∀ n, N₀ ≤ n →
      (1 - ε) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log n) ≤ PP n ∧
      PP n ≤ (1 + ε) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log n))
    (n : ℕ) (hn : N₀ ≤ n) (hn2 : 2 ≤ n) :
    1 / (2 * G * Real.log n) ≤ PP n ∧ PP n ≤ 5 / (4 * G * Real.log n) ∧
      (1 - ε) / (G * Real.log n) ≤ PP n := by
  obtain ⟨h1, h2⟩ := hN₀ n hn
  rw [hG] at h1 h2
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hq : 0 ≤ 1 / G / Real.log n := by positivity
  have e1 : 1 / (2 * G * Real.log n) = (1 / 2) * (1 / G / Real.log n) := by ring
  have e2 : 5 / (4 * G * Real.log n) = (5 / 4) * (1 / G / Real.log n) := by ring
  have e3 : (1 - ε) / (G * Real.log n) = (1 - ε) * (1 / G / Real.log n) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hq) h1
  · rw [e2]
    exact le_trans h2 (mul_le_mul_of_nonneg_right (by linarith) hq)
  · rw [e3]
    exact h1

theorem dis_low (ε G X : ℝ) (y : ℕ) (hG0 : 0 < G) (hG2 : G ≤ 2) (hε3 : ε ≤ 1 / 100)
    (hX1 : 100 ≤ X) (hy2 : 2 ≤ y)
    (hu1 : 10 ≤ Real.log X) (hu3 : 200 * Real.log X ≤ ε * X)
    (hLY3u : Real.log (y : ℝ) ≤ 3 * Real.log X) (hLY0 : 0 ≤ Real.log (y : ℝ))
    (hPP : 1 / (2 * G * Real.log ((2 * y : ℕ) : ℝ)) ≤ PP (2 * y)) :
    (PP (2 * y))⁻¹ ≤ X := by
  have hX0 : 0 < X := by linarith
  have hL2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL2le : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hYpos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hlog : 0 < Real.log ((2 * y : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * y))
  have h2 : (PP (2 * y))⁻¹ ≤ 2 * G * Real.log ((2 * y : ℕ) : ℝ) := by
    rw [inv_le_comm₀ (PP_pos _) (by positivity)]
    rw [one_div] at hPP
    exact hPP
  have h3 : Real.log ((2 * y : ℕ) : ℝ) = Real.log 2 + Real.log (y : ℝ) := by
    push_cast
    rw [Real.log_mul (by norm_num) hYpos.ne']
  rw [h3] at h2
  have h4 : Real.log 2 + Real.log (y : ℝ) ≤ 1 + 3 * Real.log X := by linarith
  have h5 : 2 * G * (Real.log 2 + Real.log (y : ℝ)) ≤ 2 * 2 * (1 + 3 * Real.log X) :=
    mul_le_mul (by linarith) h4 (by linarith) (by norm_num)
  have h6 : ε * X ≤ 1 / 100 * X := mul_le_mul_of_nonneg_right hε3 hX0.le
  linarith

theorem dis_up (ε G X : ℝ) (N₀ x : ℕ) (hG : Real.exp (-Real.eulerMascheroniConstant) = 1 / G)
    (hG0 : 0 < G) (hG1 : 3 / 2 ≤ G) (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 100)
    (hN₀ : ∀ n, N₀ ≤ n →
      (1 - ε) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log n) ≤ PP n ∧
      PP n ≤ (1 + ε) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log n))
    (hx3 : 3 ≤ x) (hlogx : Real.log (x : ℝ) = X) (hexpX : Real.exp X = x)
    (hX1 : 100 ≤ X) (hX6 : 2 * (N₀ : ℝ) + 1 ≤ X)
    (m : ℕ) (hm : ((x : ℝ) - 1) / 2 ≤ m) : Real.log 2 + X < (PP m)⁻¹ := by
  have hxR : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hxpos : (0 : ℝ) < x := by linarith
  have hxX : X + 1 ≤ (x : ℝ) := by
    have h1 := Real.add_one_le_exp X
    rw [hexpX] at h1
    exact h1
  have hmN₀ : N₀ ≤ m := by
    have : (N₀ : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hx3' : (x : ℝ) / 3 ≤ m := by linarith
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  obtain ⟨-, hPm, -⟩ := dis_PP ε G N₀ hG hG0 hε0 hε3 hN₀ m hmN₀ hm2
  have hlogm : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm2)
  have hinv : 4 * G * Real.log m / 5 ≤ (PP m)⁻¹ := by
    have e : 4 * G * Real.log m / 5 = (5 / (4 * G * Real.log m))⁻¹ := by
      rw [inv_div]
    rw [e]
    exact inv_anti₀ (PP_pos m) hPm
  have hlogm2 : X - 2 ≤ Real.log m := by
    have h1 : Real.log ((x : ℝ) / 3) ≤ Real.log m :=
      Real.log_le_log (by linarith) hx3'
    rw [Real.log_div hxpos.ne' (by norm_num), hlogx] at h1
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    linarith
  have h4 : 6 / 5 * Real.log m ≤ 4 * G * Real.log m / 5 := by
    have := mul_le_mul_of_nonneg_right hG1 hlogm.le
    linarith
  have hL2le : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  linarith

theorem dis_JB (c ε X : ℝ) (y T : ℕ) (hε0 : 0 < ε) (hc0 : 0 < c) (hX1 : 100 ≤ X)
    (hThalf : ε * X / 2 ≤ T) (hTsq : (T : ℝ) ^ 2 ≤ y) (hT1 : 1 ≤ T)
    (hYlow : c * X ^ 2 ≤ (y : ℝ)) (hY2c : (y : ℝ) ≤ 2 * c * X ^ 2) (hYbig : (6400 : ℝ) ≤ y)
    (hu1 : 10 ≤ Real.log X) (hLYu : Real.log X ≤ Real.log (y : ℝ))
    (hLY3u : Real.log (y : ℝ) ≤ 3 * Real.log X)
    (hu2 : 3136 * Real.sqrt (2 * c) / ε ^ 2 ≤ Real.log X)
    (hu4 : 6 * Real.log X ≤ ε * c * X)
    (hπ : (Nat.primeCounting y : ℝ) ≤ (1 + ε) * y / Real.log y) :
    ((1 + Nat.primeCounting y + Nat.primeCounting (Nat.sqrt y) * Nat.primeCounting (y / T) : ℕ) :
      ℝ) ≤ (1 + 2 * ε) * y / Real.log y := by
  have hX0 : 0 < X := by linarith
  have hL2le : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hA : 2 * Real.log (y : ℝ) ≤ ε * y := by
    have h2 : ε * c * X * 1 ≤ ε * c * X * X :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : ε * (c * X ^ 2) ≤ ε * y := mul_le_mul_of_nonneg_left hYlow hε0.le
    nlinarith
  have hsemi := semiprime_bound y T ε c X hε0 hc0 hX0 hThalf hTsq hT1 hY2c (by linarith)
    (by linarith) hA (by linarith)
  push_cast
  push_cast at hsemi
  have e : (1 + 2 * ε) * (y : ℝ) / Real.log y =
      (1 + ε) * y / Real.log y + ε * y / Real.log y := by ring
  rw [e]
  linarith

theorem dis_m0 (ε r LY : ℝ) (JB m₀ y : ℕ) (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 100)
    (hr1 : r ≤ 1) (hLY : 10 ≤ LY) (hYpos : (0 : ℝ) < y)
    (hJB : (JB : ℝ) ≤ (1 + 2 * ε) * y / LY)
    (hm₀ : (m₀ : ℝ) ≤ (1 + ε) * (JB : ℝ) * r) : m₀ ≤ y := by
  have hLYpos : 0 < LY := by linarith
  have h1 : (1 + ε) * (JB : ℝ) * r ≤ (1 + ε) * ((1 + 2 * ε) * y / LY) := by
    calc (1 + ε) * (JB : ℝ) * r ≤ (1 + ε) * (JB : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ = (1 + ε) * (JB : ℝ) := mul_one _
      _ ≤ (1 + ε) * ((1 + 2 * ε) * y / LY) := mul_le_mul_of_nonneg_left hJB (by linarith)
  have h2 : (1 + ε) * ((1 + 2 * ε) * y / LY) ≤ y := by
    rw [mul_div_assoc', div_le_iff₀ hLYpos]
    have h3 : (1 + ε) * (1 + 2 * ε) ≤ 2 := by nlinarith
    have h4 : (1 + ε) * (1 + 2 * ε) * y ≤ LY * y :=
      mul_le_mul_of_nonneg_right (by linarith) hYpos.le
    linarith
  have : (m₀ : ℝ) ≤ y := by linarith
  exact_mod_cast this

theorem dis_m0q (ε G β c X LY a PT lT r qbar Y JBr m0r : ℝ)
    (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 100) (hG0 : 0 < G) (hβ : β = c * G / 2)
    (hX0 : 0 < X) (hLY0 : 0 < LY) (hY0 : 0 < Y)
    (hq0 : 0 < qbar) (hJB0 : 0 ≤ JBr)
    (hm₀le : m0r ≤ (1 + ε) * JBr * r)
    (h13 : r * qbar = 1 / (X * a * PT))
    (hPT0 : 0 < PT) (hlT0 : 0 < lT) (hPT : (1 - ε) / (G * lT) ≤ PT)
    (hlT : lT ≤ LY / 2) (ha : 1 - ε ≤ a)
    (hJB : JBr ≤ (1 + 2 * ε) * Y / LY)
    (hYup : Y ≤ (1 + ε) * c * X ^ 2) :
    m0r * qbar ≤ (1 + ε) ^ 2 * (1 + 2 * ε) * (1 + 3 * ε) * β * X := by
  have h1ε : 0 < 1 - ε := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / (1 - ε) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    exact one_div_pos.mpr h1ε
  have hs1 : s * (1 - ε) = 1 := by
    rw [hs]
    exact div_mul_cancel₀ 1 h1ε.ne'
  have hs2 : s ^ 2 ≤ 1 + 3 * ε := by
    have h := inv_one_sub_sq_le hε0.le hε3
    have e : s ^ 2 = 1 / (1 - ε) ^ 2 := by rw [hs, div_pow, one_pow]
    rw [e]
    exact h
  have h12 : m0r * qbar ≤ (1 + ε) * JBr * r * qbar := mul_le_mul_of_nonneg_right hm₀le hq0.le
  have h14 : 1 / PT ≤ G * lT * s := by
    rw [div_le_iff₀ hPT0]
    have h := hPT
    rw [div_le_iff₀ (by positivity)] at h
    have h' := mul_le_mul_of_nonneg_left h hs0.le
    rw [hs1] at h'
    linarith
  have h15a : 1 / (X * a) ≤ s / X := by
    rw [div_le_div_iff₀ (by positivity) hX0]
    have h := mul_le_mul_of_nonneg_left ha (mul_nonneg hs0.le hX0.le)
    have e : s * X * (1 - ε) = X * (s * (1 - ε)) := by ring
    rw [e, hs1] at h
    linarith
  have h15 : 1 / (X * a * PT) ≤ G * (LY / 2) * s ^ 2 / X := by
    have e1 : 1 / (X * a * PT) = (1 / PT) * (1 / (X * a)) := by ring
    have h1 : (1 / PT) * (1 / (X * a)) ≤ (G * lT * s) * (s / X) :=
      mul_le_mul h14 h15a (by positivity) (by positivity)
    have h2 : G * lT * s * (s / X) ≤ G * (LY / 2) * s * (s / X) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hs0.le
      exact mul_le_mul_of_nonneg_left hlT hG0.le
    have e2 : G * (LY / 2) * s * (s / X) = G * (LY / 2) * s ^ 2 / X := by ring
    rw [e1]
    linarith
  have h18 : m0r * qbar ≤ (1 + ε) * JBr * (G * (LY / 2) * s ^ 2 / X) := by
    have e : (1 + ε) * JBr * r * qbar = (1 + ε) * JBr * (r * qbar) := by ring
    rw [e, h13] at h12
    exact h12.trans (mul_le_mul_of_nonneg_left h15 (by positivity))
  have hJB' : JBr * LY ≤ (1 + 2 * ε) * Y := by
    have := (le_div_iff₀ hLY0).mp hJB
    linarith
  have h20 : (1 + ε) * JBr * (G * (LY / 2) * s ^ 2 / X) ≤
      (1 + ε) * ((1 + 2 * ε) * Y) * (G * s ^ 2 / (2 * X)) := by
    have e : (1 + ε) * JBr * (G * (LY / 2) * s ^ 2 / X) =
        (1 + ε) * (JBr * LY) * (G * s ^ 2 / (2 * X)) := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hJB' (by linarith)
  have h21 : Y * (G / (2 * X)) ≤ (1 + ε) * β * X := by
    rw [hβ]
    have h := mul_le_mul_of_nonneg_right hYup (show 0 ≤ G / (2 * X) by positivity)
    have e : (1 + ε) * c * X ^ 2 * (G / (2 * X)) = (1 + ε) * (c * G / 2) * X := by
      rw [mul_div_assoc', div_eq_iff (by positivity)]
      ring
    linarith
  have h22 : (1 + ε) * ((1 + 2 * ε) * Y) * (G * s ^ 2 / (2 * X)) ≤
      (1 + ε) * (1 + 2 * ε) * (1 + 3 * ε) * ((1 + ε) * β * X) := by
    have e : (1 + ε) * ((1 + 2 * ε) * Y) * (G * s ^ 2 / (2 * X)) =
        (1 + ε) * (1 + 2 * ε) * s ^ 2 * (Y * (G / (2 * X))) := by ring
    rw [e]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs2 (by positivity)) h21 (by positivity)
      (by positivity)
  have e : (1 + ε) * (1 + 2 * ε) * (1 + 3 * ε) * ((1 + ε) * β * X) =
      (1 + ε) ^ 2 * (1 + 2 * ε) * (1 + 3 * ε) * β * X := by ring
  linarith

theorem dis_Ebar (ε β X Mr m0r M1r qbar Vbar : ℝ) (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 100)
    (hβ0 : 0 ≤ β) (hX0 : 0 < X) (hMpos : 0 < Mr) (hMsum : Mr ≤ m0r + M1r)
    (hq0 : 0 < qbar) (hV0 : 0 < Vbar) (hVε : Vbar ≤ ε / 2) (hVq : Vbar ≤ qbar * (1 + 14 * ε))
    (hm0 : m0r * qbar ≤ (1 + ε) ^ 2 * (1 + 2 * ε) * (1 + 3 * ε) * β * X)
    (hM1 : M1r * qbar ≤ ε * X) :
    Mr * Vbar / (1 - Vbar) ≤ (1 + 30 * ε) * β * X + 2 * ε * X := by
  have h1 : Mr * Vbar / (1 - Vbar) ≤ (1 + ε) * (Mr * Vbar) := by
    rw [div_le_iff₀ (by linarith)]
    have h0 : 1 ≤ (1 + ε) * (1 - Vbar) := by
      nlinarith [mul_nonneg hε0.le (sub_nonneg.mpr hVε), mul_nonneg hε0.le (sub_nonneg.mpr hε3)]
    have h00 : Mr * Vbar * 1 ≤ Mr * Vbar * ((1 + ε) * (1 - Vbar)) :=
      mul_le_mul_of_nonneg_left h0 (by positivity)
    linarith
  have h2 : Mr * Vbar ≤ (1 + 14 * ε) * (Mr * qbar) := by
    have := mul_le_mul_of_nonneg_left hVq hMpos.le
    linarith
  have h3 : Mr * qbar ≤ m0r * qbar + M1r * qbar := by
    have := mul_le_mul_of_nonneg_right hMsum hq0.le
    linarith
  have hpoly := poly_bound hε0.le hε3
  have h22 : ((1 + ε) ^ 3 * (1 + 2 * ε) * (1 + 3 * ε) * (1 + 14 * ε)) * (β * X) ≤
      (1 + 30 * ε) * (β * X) := mul_le_mul_of_nonneg_right hpoly (by positivity)
  have h23 : (1 + ε) * (1 + 14 * ε) * (ε * X) ≤ 2 * (ε * X) := by
    have : (1 + ε) * (1 + 14 * ε) ≤ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h24 : (1 + ε) * (Mr * Vbar) ≤
      (1 + ε) * ((1 + 14 * ε) * (m0r * qbar + M1r * qbar)) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (by linarith))
  have h25 : (1 + ε) * ((1 + 14 * ε) * (m0r * qbar + M1r * qbar)) ≤
      (1 + ε) * ((1 + 14 * ε) *
        ((1 + ε) ^ 2 * (1 + 2 * ε) * (1 + 3 * ε) * β * X + ε * X)) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
  have e : (1 + ε) * ((1 + 14 * ε) *
      ((1 + ε) ^ 2 * (1 + 2 * ε) * (1 + 3 * ε) * β * X + ε * X)) =
      ((1 + ε) ^ 3 * (1 + 2 * ε) * (1 + 3 * ε) * (1 + 14 * ε)) * (β * X) +
        (1 + ε) * (1 + 14 * ε) * (ε * X) := by ring
  linarith

theorem dis_final (ε β d X Ebar Kr : ℝ) (x T : ℕ) (hε0 : 0 < ε)
    (hε1 : ε ≤ (1 - β) / 1000) (hβ0 : 0 < β) (hβ1 : β < 1) (hd : d = (1 - β) / 4)
    (hxpos : (0 : ℝ) < x) (hlogx : Real.log (x : ℝ) = X) (hexpX : Real.exp X = x)
    (hX0 : 0 < X)
    (hTle : (T : ℝ) ≤ ε * X)
    (hEbar : Ebar ≤ (1 + 30 * ε) * β * X + 2 * ε * X)
    (hX9 : Real.log 2 / d + 1 ≤ X)
    (hX11 : Real.log (4 * (1 + ε) / ε) / ε ≤ X)
    (hK2 : 2 * X ≤ Kr) :
    (x : ℝ) ^ d < x * (ε / (1 + ε) * (Real.exp (-Ebar) / 4) / 4 ^ T - Real.exp (-Kr)) := by
  have hdpos : 0 < d := by
    rw [hd]
    linarith
  have hL2le : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hxd : (x : ℝ) ^ d = Real.exp (d * X) := by
    rw [Real.rpow_def_of_pos hxpos, hlogx, mul_comm]
  have hconst : Real.exp (-(ε * X)) ≤ ε / (1 + ε) / 4 := by
    have h1 : Real.log (4 * (1 + ε) / ε) ≤ ε * X := by
      have := (div_le_iff₀ hε0).mp hX11
      linarith
    have h2 : Real.exp (-(ε * X)) ≤ Real.exp (-Real.log (4 * (1 + ε) / ε)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg (Real.log (4 * (1 + ε) / ε)), Real.exp_log (by positivity)] at h2
    have e : (4 * (1 + ε) / ε)⁻¹ = ε / (1 + ε) / 4 := by
      rw [inv_div, div_div, mul_comm]
    rw [e] at h2
    exact h2
  have h4T : (4 : ℝ) ^ T ≤ Real.exp (2 * ε * X) := by
    have h1 : (4 : ℝ) ^ T = Real.exp (T * Real.log 4) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [h1]
    apply Real.exp_le_exp.mpr
    have h2 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      linarith
    have h3 : (T : ℝ) * Real.log 4 ≤ ε * X * 2 :=
      mul_le_mul hTle h2 (Real.log_nonneg (by norm_num)) (by positivity)
    linarith
  have hE3 : Ebar + 3 * ε * X ≤ (1 - 2 * d) * X := by
    rw [hd]
    have h3 : (1 + 30 * ε) * β + 5 * ε ≤ 1 - 2 * ((1 - β) / 4) := by
      nlinarith [mul_nonneg hε0.le (sub_nonneg.mpr hβ1.le)]
    have h4 := mul_le_mul_of_nonneg_right h3 hX0.le
    linarith
  have hmain : Real.exp (-((1 - 2 * d) * X)) ≤
      ε / (1 + ε) * (Real.exp (-Ebar) / 4) / 4 ^ T := by
    have h5 : Real.exp (-((1 - 2 * d) * X)) ≤ Real.exp (-(ε * X)) * Real.exp (-Ebar) *
        Real.exp (-(2 * ε * X)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    have h7 : Real.exp (-Ebar) * Real.exp (-(2 * ε * X)) ≤ Real.exp (-Ebar) / 4 ^ T := by
      rw [Real.exp_neg (2 * ε * X), div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact inv_anti₀ (by positivity) h4T
    have h6 : Real.exp (-(ε * X)) * Real.exp (-Ebar) * Real.exp (-(2 * ε * X)) ≤
        ε / (1 + ε) / 4 * (Real.exp (-Ebar) / 4 ^ T) := by
      rw [mul_assoc]
      exact mul_le_mul hconst h7 (by positivity) (by positivity)
    have e : ε / (1 + ε) / 4 * (Real.exp (-Ebar) / 4 ^ T) =
        ε / (1 + ε) * (Real.exp (-Ebar) / 4) / 4 ^ T := by ring
    rw [e] at h6
    exact h5.trans h6
  have hxe : (x : ℝ) * Real.exp (-Kr) ≤ Real.exp (-X) := by
    rw [← hexpX, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hxm : Real.exp (2 * d * X) ≤ (x : ℝ) * Real.exp (-((1 - 2 * d) * X)) := by
    rw [← hexpX, ← Real.exp_add]
    apply le_of_eq
    congr 1
    ring
  have hdX : Real.log 2 ≤ d * X := by
    have := (div_le_iff₀ hdpos).mp (by linarith : Real.log 2 / d ≤ X)
    linarith
  have hed : 2 ≤ Real.exp (d * X) := by
    have := Real.exp_le_exp.mpr hdX
    rwa [Real.exp_log (by norm_num)] at this
  have hsq : Real.exp (2 * d * X) = Real.exp (d * X) * Real.exp (d * X) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexpneg : Real.exp (-X) < 1 := by
    have := Real.exp_lt_exp.mpr (by linarith : -X < 0)
    rwa [Real.exp_zero] at this
  rw [hxd, mul_sub]
  have h1 : (x : ℝ) * Real.exp (-((1 - 2 * d) * X)) ≤
      (x : ℝ) * (ε / (1 + ε) * (Real.exp (-Ebar) / 4) / 4 ^ T) :=
    mul_le_mul_of_nonneg_left hmain hxpos.le
  have h2 : 2 * Real.exp (d * X) ≤ Real.exp (d * X) * Real.exp (d * X) :=
    mul_le_mul_of_nonneg_right hed (Real.exp_pos _).le
  linarith

end GranvilleH1

end GDevDB

section GDevDC

open Finset Filter Topology

namespace GranvilleH1

theorem discharge (c ε G β d : ℝ) (D N₀ x y K : ℕ)
    (hc0 : 0 < c) (hG : Real.exp (-Real.eulerMascheroniConstant) = 1 / G)
    (hG1 : 3 / 2 ≤ G) (hG2 : G ≤ 2)
    (hβ : β = c * G / 2) (hβ1 : β < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ (1 - β) / 1000) (hε2 : ε ≤ c) (hε3 : ε ≤ 1 / 100)
    (hd : d = (1 - β) / 4)
    (hD1 : 1500 ≤ (D : ℝ)) (hDc : 1 ≤ (D : ℝ) * c)
    (hN₀ : ∀ n, N₀ ≤ n →
      (1 - ε) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log n) ≤ PP n ∧
      PP n ≤ (1 + ε) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log n))
    (hx3 : 3 ≤ x)
    (hy : y = ⌈c * (Real.log (2 * (x : ℝ))) ^ 2⌉₊)
    (hK : K = 2 * ⌈(D : ℝ) * (y : ℝ) / Real.log (x : ℝ)⌉₊ + 1)
    (hπ : (Nat.primeCounting y : ℝ) ≤ (1 + ε) * y / Real.log y)
    (hX1 : 100 ≤ Real.log x) (hX2 : 4 * (D : ℝ) ≤ Real.log x)
    (hX3 : (2 * Real.log 2 + Real.log 2 ^ 2 + 1 / c + 1) / ε ≤ Real.log x)
    (hX4 : 16 * c / ε ^ 3 ≤ Real.log x) (hX5 : 24 * c + 1 ≤ Real.log x)
    (hX6 : 2 * (N₀ : ℝ) + 1 ≤ Real.log x)
    (hX8 : ((N₀ : ℝ) + 2) / ε ≤ Real.log x) (hX9 : Real.log 2 / d + 1 ≤ Real.log x)
    (hX10 : 1 / c ^ 2 ≤ Real.log x) (hX11 : Real.log (4 * (1 + ε) / ε) / ε ≤ Real.log x)
    (hX12 : 4 / (ε * c) ≤ Real.log x) (hX13 : 1 / ε ≤ Real.log x)
    (hX14 : 64 / c ≤ Real.log x)
    (hu1 : 10 ≤ Real.log (Real.log x))
    (hu2 : 3136 * Real.sqrt (2 * c) / ε ^ 2 ≤ Real.log (Real.log x))
    (hu3 : 200 * Real.log (Real.log x) ≤ ε * Real.log x)
    (hu4 : 6 * Real.log (Real.log x) ≤ ε * c * Real.log x)
    (hu5 : 2304 * Real.log (Real.log x) ^ 2 ≤ ε ^ 2 * Real.log x)
    (hu6 : 1700 * Real.log (Real.log x) ^ 3 ≤ ε ^ 2 * Real.log x) :
    (x : ℝ) ^ d < ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ∑ S ∈ (Icc 1 y).powersetCard k,
      ∫ t in (x : ℝ)..(2 * (x : ℝ)), Qf (Pt t) S := by
  have hxR : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hxpos : (0 : ℝ) < x := by linarith only [hxR]
  have hL : Real.log (2 * (x : ℝ)) = Real.log 2 + Real.log x :=
    Real.log_mul (by norm_num) hxpos.ne'
  have hX0 : 0 < Real.log (x : ℝ) := by linarith only [hX1]
  have hexpX : Real.exp (Real.log (x : ℝ)) = x := Real.exp_log hxpos
  have hG0 : 0 < G := by linarith only [hG1]
  have hβ0 : 0 < β := by
    rw [hβ]
    exact div_pos (mul_pos hc0 hG0) two_pos
  have hY1 : c * (Real.log 2 + Real.log x) ^ 2 ≤ (y : ℝ) := by
    rw [hy, ← hL]
    exact Nat.le_ceil _
  have hY2 : (y : ℝ) < c * (Real.log 2 + Real.log x) ^ 2 + 1 := by
    rw [hy, ← hL]
    exact Nat.ceil_lt_add_one (mul_nonneg hc0.le (sq_nonneg _))
  obtain ⟨hYlow, hYup, hcX, hY64⟩ := dis_y c ε (Real.log x) y hc0 hε0 hX1 hY1 hY2 hX3 hX14
  have hYbig : (6400 : ℝ) ≤ y := by linarith only [hY64, hX1]
  have hYpos : (0 : ℝ) < y := by linarith only [hYbig]
  have hy2 : 2 ≤ y := by exact_mod_cast (show (2 : ℝ) ≤ y by linarith only [hYbig])
  have hY2c : (y : ℝ) ≤ 2 * c * Real.log x ^ 2 := by
    have h1 : ε * (c * Real.log x ^ 2) ≤ 1 * (c * Real.log x ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hε3]) (mul_nonneg hc0.le (sq_nonneg _))
    linarith only [h1, hYup]
  obtain ⟨hLYu, hLY3u, hlX2a, hlX2b⟩ := dis_logs c (Real.log x) y hc0 hX1 hX5 hY64 hY2c
  have hLY10 : 10 ≤ Real.log (y : ℝ) := by linarith only [hLYu, hu1]
  have hεX : (N₀ : ℝ) + 2 ≤ ε * Real.log x := by
    have := (div_le_iff₀ hε0).mp hX8
    linarith only [this]
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ⌊ε * Real.log x⌋₊ := ⟨_, rfl⟩
  obtain ⟨hTle, hThalf, hTN₀, hT2, hTsq, hTy, hyT3⟩ :=
    dis_T c ε (Real.log x) N₀ y T hT hc0 hε0 hε2 hε3 hX1 hεX hYlow hY64 hY2c hX4
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = ⌊(y : ℝ) ^ ((1 : ℝ) / 5)⌋₊ := ⟨_, rfl⟩
  obtain ⟨hw2, hwy, hlogw0, hMw⟩ := dis_w y w hw hYbig hLY10
  obtain ⟨hKodd, hKge, hKy⟩ := dis_K (Real.log x) D y K hK hX0 hX2 hYbig
  have hPPall := dis_PP ε G N₀ hG hG0 hε0 hε3 hN₀
  have hyN₀ : N₀ ≤ y := hTN₀.trans hTy.le
  have hlow : (PP (2 * y))⁻¹ ≤ Real.log x :=
    dis_low ε G (Real.log x) y hG0 hG2 hε3 hX1 hy2 hu1 hu3 hLY3u (by linarith only [hLY10])
      (hPPall (2 * y) (hyN₀.trans (Nat.le_mul_of_pos_left y two_pos))
        (hy2.trans (Nat.le_mul_of_pos_left y two_pos))).1
  have hup : ∀ m : ℕ, ((x : ℝ) - 1) / 2 ≤ m → Real.log (2 * x) < (PP m)⁻¹ := by
    intro m hm
    rw [hL]
    exact dis_up ε G (Real.log x) N₀ x hG hG0 hG1 hε0 hε3 hN₀ hx3 rfl hexpX hX1 hX6 m hm
  have hyx : 2 * y ≤ x := dis_2y c (Real.log x) x y hX0 hexpX hX5 hY2c
  have hJB := dis_JB c ε (Real.log x) y T hε0 hc0 hX1 hThalf hTsq (le_trans one_le_two hT2)
    hYlow hY2c hYbig
    hu1 hLYu hLY3u hu2 hu4 hπ
  obtain ⟨JB, hJBdef⟩ : ∃ JB : ℕ, JB = 1 + Nat.primeCounting y +
      Nat.primeCounting (Nat.sqrt y) * Nat.primeCounting (y / T) := ⟨_, rfl⟩
  rw [← hJBdef] at hJB
  have hr0 : 0 ≤ PP y / PP T := div_nonneg (PP_nonneg y) (PP_nonneg T)
  have hr1 : PP y / PP T ≤ 1 := by
    rw [div_le_one (PP_pos T)]
    exact PP_anti hTy.le
  have hJr0 : 0 ≤ (1 + ε) * (JB : ℝ) * (PP y / PP T) :=
    mul_nonneg (mul_nonneg (by linarith only [hε0]) (Nat.cast_nonneg _)) hr0
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, m₀ = ⌊(1 + ε) * (JB : ℝ) * (PP y / PP T)⌋₊ := ⟨_, rfl⟩
  have hm₀le : (m₀ : ℝ) ≤ (1 + ε) * (JB : ℝ) * (PP y / PP T) := by
    rw [hm₀]
    exact Nat.floor_le hJr0
  have hJBm₀ : (1 + ε) * (JB : ℝ) * (PP y / PP T) ≤ m₀ + 1 := by
    rw [hm₀]
    exact (Nat.lt_floor_add_one _).le
  have hm₀y : m₀ ≤ y :=
    dis_m0 ε (PP y / PP T) (Real.log y) JB m₀ y hε0 hε3 hr1 hLY10 hYpos hJB hm₀le
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℕ, M₁ = ⌈Real.log x * Real.sqrt (Real.log x)⌉₊ := ⟨_, rfl⟩
  obtain ⟨hM₁y, hXM₁, hM₁le⟩ := dis_M c (Real.log x) y M₁ hM₁ hc0 hX1 hX10 hYlow
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = max m₀ M₁ := ⟨_, rfl⟩
  have hm₀M : m₀ ≤ M := by
    rw [hM]
    exact le_max_left _ _
  have hM₁M : M₁ ≤ M := by
    rw [hM]
    exact le_max_right _ _
  have hMy : M ≤ y := by
    rw [hM]
    exact max_le hm₀y hM₁y
  have hMX : Real.log x ≤ (M : ℝ) := hXM₁.trans (by exact_mod_cast hM₁M)
  have hMpos : (0 : ℝ) < M := by linarith only [hMX, hX0]
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by linarith only [hMX, hX1]
    exact_mod_cast this
  have hMsum : (M : ℝ) ≤ m₀ + M₁ := by
    have : M ≤ m₀ + M₁ := by
      rw [hM]
      exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    exact_mod_cast this
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / Real.log (Real.log 2 + Real.log x) := ⟨_, rfl⟩
  obtain ⟨hδ0, hδ1, hδlog, hδsq⟩ := dis_delta ε (Real.log x) δ hδ hε0 hε3 hu1 hlX2a hlX2b
  have hεcX : 4 ≤ ε * (c * Real.log x) := by
    have h1 := (div_le_iff₀ (mul_pos hε0 hc0)).mp hX12
    linarith only [h1]
  have hεy : 4 * Real.log x ≤ ε * y := by
    have h1 : 4 * Real.log x ≤ ε * (c * Real.log x) * Real.log x :=
      mul_le_mul_of_nonneg_right hεcX hX0.le
    have h2 : ε * (c * Real.log x ^ 2) ≤ ε * y := mul_le_mul_of_nonneg_left hYlow hε0.le
    linarith only [h1, h2]
  have hy1 : 1 / 2 ≤ 1 - 1 / (y : ℝ) := by
    have : 1 / (y : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hYpos (by norm_num)]
      linarith only [hYbig]
    linarith only [this]
  have hy1ε : 1 - ε ≤ 1 - 1 / (y : ℝ) := by
    have : 1 / (y : ℝ) ≤ ε := by
      rw [div_le_iff₀ hYpos]
      linarith only [hεy, hX1]
    linarith only [this]
  obtain ⟨qbar, hqbar⟩ : ∃ q : ℝ, q = 1 / (Real.log x * (1 - 1 / (y : ℝ)) * PP y) := ⟨_, rfl⟩
  obtain ⟨hq0, hqLY, hqu⟩ := dis_qbar G (Real.log x) (1 - 1 / (y : ℝ)) (PP y) (Real.log y)
    (Real.log (Real.log x)) qbar hqbar hG0 hG2 hX0 hy1 (by linarith only [hLY10]) hLY3u
    (hPPall y hyN₀ hy2).1
  obtain ⟨Vbar, hVbar⟩ : ∃ V : ℝ, V = qbar * Real.exp (4 / ((y : ℝ) + 1) +
      5 * δ * Real.log (Real.log 2 + Real.log x) + 1 / (M : ℝ)) := ⟨_, rfl⟩
  have hεM : 1 ≤ ε * (M : ℝ) := by
    have h1 := (div_le_iff₀ hε0).mp hX13
    have h2 : ε * Real.log x ≤ ε * (M : ℝ) := mul_le_mul_of_nonneg_left hMX hε0.le
    linarith only [h1, h2]
  obtain ⟨hV0, hVq, hV2, hVε, hLmin⟩ := dis_Vbar ε (Real.log x) (Real.log (Real.log x)) δ
    (Real.log (Real.log 2 + Real.log x)) y M qbar Vbar hVbar hε0 hε3 hX0 hu1 hu3 hδlog
    (by linarith only [hεy, hX1]) hYpos hεM hMpos hq0 hqu
  have hVbar1 : Vbar < 1 := by linarith only [hVε, hε3]
  have hC := dis_C ε (Real.log x) (Real.log (Real.log x)) δ M qbar Vbar
    (-Real.log qbar - 4 / ((y : ℝ) + 1)) hX0 hu1 hu5 hu6 hδ0 hδ1 hδsq hMX hV0
    (by linarith only [hVε, hε3]) hV2 hqu hLmin
  have hMw0 : 0 ≤ ((y : ℝ) + 1) / (Real.log w / 2) + (w : ℝ) ^ 4 := by positivity
  have htail := dis_tail G (Real.log x) (Real.log y) y D K qbar
    (((y : ℝ) + 1) / (Real.log w / 2) + (w : ℝ) ^ 4) hG0 hG2 hX0 (by linarith only [hLY10])
    hYpos hD1
    hq0 hqLY hMw0 hMw hKge
  have hM1q := dis_M1q ε (Real.log x) (Real.log (Real.log x)) qbar M₁ hε0 hX0
    hu5 hq0 hqu hM₁le
  have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT2
  have hlogT0 : 0 < Real.log T := Real.log_pos (by linarith only [hTR])
  have hlogT : Real.log T ≤ Real.log (y : ℝ) / 2 := by
    have h1 : Real.log ((T : ℝ) ^ 2) ≤ Real.log y :=
      Real.log_le_log (pow_pos (by linarith only [hTR]) 2) hTsq
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  have h13 : PP y / PP T * qbar = 1 / (Real.log x * (1 - 1 / (y : ℝ)) * PP T) := by
    rw [hqbar]
    exact ratio_cancel (PP y) (PP T) (Real.log x * (1 - 1 / (y : ℝ))) (PP_pos y).ne'
  have hm0q := dis_m0q ε G β c (Real.log x) (Real.log y) (1 - 1 / (y : ℝ)) (PP T) (Real.log T)
    (PP y / PP T) qbar y JB m₀ hε0 hε3 hG0 hβ hX0 (by linarith only [hLY10]) hYpos hq0
    (Nat.cast_nonneg _) hm₀le h13 (PP_pos T) hlogT0 (hPPall T hTN₀ hT2).2.2 hlogT hy1ε hJB hYup
  have hEbar := dis_Ebar ε β (Real.log x) M m₀ M₁ qbar Vbar hε0 hε3 hβ0.le hX0 hMpos hMsum
    hq0 hV0 hVε hVq hm0q hM1q
  have hK2 := dis_K2 c (Real.log x) D y K hX0 (Nat.cast_nonneg _) hDc hYlow hKge
  have hfinal := dis_final ε β d (Real.log x) (M * Vbar / (1 - Vbar)) K x T hε0 hε1 hβ0 hβ1 hd
    hxpos rfl hexpX hX0 hTle hEbar hX9 hX11 hK2
  subst hqbar
  subst hJBdef
  exact core x y K T w M m₀ ε δ d Vbar hx3 hy2 hyx hlow hup (le_trans one_le_two hT2) hTy hyT3
    hw2 hwy hKodd
    hKy hm₀M hMy hM1 hε0 hJBm₀ hδ0 hδ1 (by rw [hL]; exact hVbar.ge) hVbar1 hC htail hfinal

end GranvilleH1

end GDevDC

section GDevDE

open Finset Filter Topology

namespace GranvilleH1

theorem log_sq_step (c : ℝ) (hc0 : 0 < c) (t : ℝ) (ht1 : 1 ≤ t) (ht : 64 * c ^ 2 ≤ t) :
    c * Real.log (2 * (t + 1)) ^ 2 ≤ c * Real.log (2 * t) ^ 2 + 1 := by
  have htpos : 0 < t := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt t := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    exact Real.sqrt_pos.mpr htpos
  have hss : s * s = t := by
    rw [hs]
    exact Real.mul_self_sqrt htpos.le
  have hb0 : 0 ≤ Real.log (2 * t) := Real.log_nonneg (by linarith)
  have hba : Real.log (2 * t) ≤ Real.log (2 * (t + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hab : Real.log (2 * (t + 1)) - Real.log (2 * t) ≤ 1 / t := by
    have h2t : (2 * t) ≠ 0 := by positivity
    have h2t1 : (2 * (t + 1)) ≠ 0 := by positivity
    rw [← Real.log_div h2t1 h2t]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * (t + 1) / (2 * t) by positivity)
    have e : 2 * (t + 1) / (2 * t) - 1 = 1 / t := by
      rw [div_sub_one h2t, div_eq_div_iff h2t htpos.ne']
      ring
    rw [e] at h1
    exact h1
  have ha8 : Real.log (2 * (t + 1)) ≤ 4 * s := by
    have hpos : (0 : ℝ) < 2 * (t + 1) := by linarith
    have h1 : Real.log (Real.sqrt (2 * (t + 1))) ≤ Real.sqrt (2 * (t + 1)) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)
    rw [Real.log_sqrt hpos.le] at h1
    have h2 : Real.sqrt (2 * (t + 1)) ≤ 2 * s := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    linarith
  have hsc : 8 * c ≤ s := by
    by_contra hcon
    have hcon' : s < 8 * c := not_le.mp hcon
    have := mul_lt_mul'' hcon' hcon' hs0.le hs0.le
    nlinarith
  have h1 : (Real.log (2 * (t + 1)) - Real.log (2 * t)) *
      (Real.log (2 * (t + 1)) + Real.log (2 * t)) ≤ (1 / t) * (8 * s) :=
    mul_le_mul hab (by linarith) (by linarith) (by positivity)
  have h2 : (1 / t) * (8 * s) = 8 / s := by
    rw [← hss, div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) hs0.ne']
    ring
  have h3 : c * (8 / s) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hs0]
    linarith
  have h4 : c * ((Real.log (2 * (t + 1)) - Real.log (2 * t)) *
      (Real.log (2 * (t + 1)) + Real.log (2 * t))) ≤ c * (8 / s) := by
    rw [← h2]
    exact mul_le_mul_of_nonneg_left h1 hc0.le
  nlinarith

theorem ceil_step (c : ℝ) (hc0 : 0 < c) (x : ℕ) (hx1 : 1 ≤ x) (hx : 64 * c ^ 2 ≤ (x : ℝ)) :
    ⌈c * Real.log (2 * ((x + 1 : ℕ) : ℝ)) ^ 2⌉₊ ≤ ⌈c * Real.log (2 * (x : ℝ)) ^ 2⌉₊ + 1 := by
  apply Nat.ceil_le.mpr
  have h := log_sq_step c hc0 x (by exact_mod_cast hx1) hx
  have h2 := Nat.le_ceil (c * Real.log (2 * (x : ℝ)) ^ 2)
  push_cast
  linarith

theorem nat_ivt (f : ℕ → ℕ) (x₀ n : ℕ) (hstep : ∀ x, x₀ ≤ x → f (x + 1) ≤ f x + 1)
    (h0 : f x₀ ≤ n) (hbig : ∃ x, x₀ ≤ x ∧ n ≤ f x) : ∃ x, x₀ ≤ x ∧ f x = n := by
  obtain ⟨x₁, hx₁, hn⟩ := hbig
  have key : ∀ k : ℕ, n ≤ f (x₀ + k) → ∃ x, x₀ ≤ x ∧ f x = n := by
    intro k
    induction k with
    | zero =>
      intro h
      exact ⟨x₀, le_rfl, le_antisymm h0 h⟩
    | succ k ih =>
      intro h
      by_cases hk : n ≤ f (x₀ + k)
      · exact ih hk
      · have hk' : f (x₀ + k) < n := not_le.mp hk
        have h1 := hstep (x₀ + k) (Nat.le_add_right _ _)
        have e : x₀ + (k + 1) = x₀ + k + 1 := by omega
        rw [e] at h
        refine ⟨x₀ + k + 1, by omega, ?_⟩
        omega
  have e : x₁ = x₀ + (x₁ - x₀) := by omega
  rw [e] at hn
  exact key _ hn

theorem ceil_unbounded (c : ℝ) (hc0 : 0 < c) (n x₀ : ℕ) :
    ∃ x : ℕ, x₀ ≤ x ∧ n ≤ ⌈c * Real.log (2 * (x : ℝ)) ^ 2⌉₊ := by
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = max x₀ (⌈Real.exp (Real.sqrt (n / c))⌉₊ + 1) := ⟨_, rfl⟩
  refine ⟨x, by rw [hx]; exact le_max_left _ _, ?_⟩
  have h1 : Real.exp (Real.sqrt (n / c)) ≤ (x : ℝ) := by
    have h2 : ⌈Real.exp (Real.sqrt (n / c))⌉₊ + 1 ≤ x := by
      rw [hx]
      exact le_max_right _ _
    have h3 := Nat.le_ceil (Real.exp (Real.sqrt (n / c)))
    have h4 : ((⌈Real.exp (Real.sqrt (n / c))⌉₊ + 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast h2
    push_cast at h4
    linarith
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) h1
  have h5 : Real.sqrt (n / c) ≤ Real.log (2 * (x : ℝ)) := by
    calc Real.sqrt (n / c) = Real.log (Real.exp (Real.sqrt (n / c))) := (Real.log_exp _).symm
      _ ≤ Real.log (2 * (x : ℝ)) := Real.log_le_log (Real.exp_pos _) (by linarith)
  have h6 : (n : ℝ) / c ≤ Real.log (2 * (x : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have h7 : (n : ℝ) ≤ c * Real.log (2 * (x : ℝ)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h6 hc0.le
    rwa [mul_div_cancel₀ _ hc0.ne'] at this
  exact Nat.cast_le.mp (h7.trans (Nat.le_ceil _))

theorem exists_good_x (c ε : ℝ) (hc0 : 0 < c) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (P : ℕ → Prop)
    (hP : ∀ᶠ x : ℕ in atTop, P x) (N : ℕ) :
    ∃ x y : ℕ, N ≤ x ∧ P x ∧ y = ⌈c * (Real.log (2 * (x : ℝ))) ^ 2⌉₊ ∧
      (Nat.primeCounting y : ℝ) ≤ (1 + ε) * y / Real.log y := by
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp hP
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℕ, x₀ = max (max N x₂) (⌈64 * c ^ 2⌉₊ + 1) := ⟨_, rfl⟩
  have h1 : N ≤ x₀ := by
    rw [hx₀]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : x₂ ≤ x₀ := by
    rw [hx₀]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : ⌈64 * c ^ 2⌉₊ + 1 ≤ x₀ := by
    rw [hx₀]
    exact le_max_right _ _
  have hstep : ∀ x : ℕ, x₀ ≤ x →
      (fun x : ℕ => ⌈c * (Real.log (2 * (x : ℝ))) ^ 2⌉₊) (x + 1) ≤
        (fun x : ℕ => ⌈c * (Real.log (2 * (x : ℝ))) ^ 2⌉₊) x + 1 := by
    intro x hx
    apply ceil_step c hc0 x (by omega)
    have h4 : (64 * c ^ 2 : ℝ) ≤ ⌈64 * c ^ 2⌉₊ := Nat.le_ceil _
    have h5 : ((⌈64 * c ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast h3.trans hx
    push_cast at h5
    linarith
  obtain ⟨n, hn, hπ⟩ := pi_frequently hε0 hε1
    ((fun x : ℕ => ⌈c * (Real.log (2 * (x : ℝ))) ^ 2⌉₊) x₀)
  obtain ⟨x, hx, hfx⟩ := nat_ivt (fun x : ℕ => ⌈c * (Real.log (2 * (x : ℝ))) ^ 2⌉₊) x₀ n
    hstep hn (ceil_unbounded c hc0 n x₀)
  exact ⟨x, n, h1.trans hx, hx₂ x (h2.trans hx), hfx.symm, hπ⟩

theorem ev_log_ge (A : ℝ) : ∀ᶠ x : ℕ in atTop, A ≤ Real.log (x : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop A

theorem ev_loglog_ge (A : ℝ) : ∀ᶠ x : ℕ in atTop, A ≤ Real.log (Real.log (x : ℝ)) :=
  (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop A

theorem ev_loglog_pow (n : ℕ) (k a : ℝ) (hk : 0 < k) (ha : 0 < a) :
    ∀ᶠ x : ℕ in atTop, k * Real.log (Real.log (x : ℝ)) ^ n ≤ a * Real.log (x : ℝ) := by
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := n)).bound (show 0 < a / k by positivity)
  have h2 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually h1
  filter_upwards [h2, ev_log_ge 0] with x hx hx0
  simp only [Function.comp_apply, id_eq, Real.norm_eq_abs] at hx
  have h3 : Real.log (Real.log (x : ℝ)) ^ n ≤ a / k * Real.log (x : ℝ) := by
    calc Real.log (Real.log (x : ℝ)) ^ n ≤ |Real.log (Real.log (x : ℝ)) ^ n| := le_abs_self _
      _ ≤ a / k * |Real.log (x : ℝ)| := hx
      _ = a / k * Real.log (x : ℝ) := by rw [abs_of_nonneg hx0]
  have h4 := mul_le_mul_of_nonneg_left h3 hk.le
  have e : k * (a / k * Real.log (x : ℝ)) = a * Real.log (x : ℝ) := by
    rw [← mul_assoc, mul_div_cancel₀ _ hk.ne']
  linarith

end GranvilleH1

end GDevDE

section GDevDF

open Finset Filter Topology

namespace GranvilleH1

theorem euler_exp_bounds :
    3 / 2 ≤ Real.exp Real.eulerMascheroniConstant ∧ Real.exp Real.eulerMascheroniConstant ≤ 2 := by
  constructor
  · have h1 := Real.add_one_le_exp (1 / 2 : ℝ)
    have h2 : Real.exp (1 / 2) ≤ Real.exp Real.eulerMascheroniConstant :=
      Real.exp_le_exp.mpr Real.one_half_lt_eulerMascheroniConstant.le
    linarith
  · have h1 : Real.exp Real.eulerMascheroniConstant ≤ Real.exp (2 / 3) :=
      Real.exp_le_exp.mpr Real.eulerMascheroniConstant_lt_two_thirds.le
    have h2 : Real.exp (2 / 3) ≤ 2 := by
      have h3 : Real.exp (2 / 3) ^ 3 = Real.exp 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      by_contra hcon
      have hcon' : 2 < Real.exp (2 / 3) := not_le.mp hcon
      have h5 : (2 : ℝ) ^ 3 < Real.exp (2 / 3) ^ 3 :=
        pow_lt_pow_left₀ hcon' (by norm_num) (by norm_num)
      rw [h3] at h5
      have h6 := exp_two_le
      norm_num at h5
      linarith
    linarith

theorem main_claim (c : ℝ) (hc0 : 0 < c)
    (hc2 : c < 2 * Real.exp (-Real.eulerMascheroniConstant)) :
    ∃ (d : ℝ) (D : ℕ), 0 < d ∧ 0 < D ∧ ∀ N : ℕ, ∃ x y K : ℕ,
      N ≤ x ∧ 3 ≤ x ∧ y = ⌈c * (Real.log (2 * (x : ℝ))) ^ 2⌉₊ ∧
      K = 2 * ⌈(D : ℝ) * (y : ℝ) / Real.log (x : ℝ)⌉₊ + 1 ∧
      (x : ℝ) ^ d < ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ∑ S ∈ (Icc 1 y).powersetCard k,
        ∫ t in (x : ℝ)..(2 * (x : ℝ)), Qf (Pt t) S := by
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = Real.exp Real.eulerMascheroniConstant := ⟨_, rfl⟩
  obtain ⟨hG1, hG2⟩ := euler_exp_bounds
  rw [← hGdef] at hG1 hG2
  have hG0 : 0 < G := by linarith
  have hG : Real.exp (-Real.eulerMascheroniConstant) = 1 / G := by
    rw [hGdef, Real.exp_neg, one_div]
  have hcG : c * G < 2 := by
    rw [hG] at hc2
    have h := mul_lt_mul_of_pos_right hc2 hG0
    rwa [mul_assoc, one_div_mul_cancel hG0.ne', mul_one] at h
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = c * G / 2 := ⟨_, rfl⟩
  have hβ1 : β < 1 := by
    rw [hβ]
    linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (min ((1 - β) / 1000) c) (1 / 100) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (lt_min (by linarith) hc0) (by norm_num)
  have hε1 : ε ≤ (1 - β) / 1000 := by
    rw [hε]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ c := by
    rw [hε]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ 1 / 100 := by
    rw [hε]
    exact min_le_right _ _
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (1 - β) / 4 := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    linarith
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌈max (1500 : ℝ) (1 / c)⌉₊ := ⟨_, rfl⟩
  have hDge : max (1500 : ℝ) (1 / c) ≤ (D : ℝ) := by
    rw [hD]
    exact Nat.le_ceil _
  have hD1 : 1500 ≤ (D : ℝ) := (le_max_left _ _).trans hDge
  have hDc : 1 ≤ (D : ℝ) * c := by
    have h1 : 1 / c ≤ (D : ℝ) := (le_max_right _ _).trans hDge
    have h2 := (div_le_iff₀ hc0).mp h1
    linarith
  have hD0 : 0 < D := by
    have : (0 : ℝ) < D := by linarith
    exact_mod_cast this
  obtain ⟨N₀, hN₀⟩ := PP_bounds hε0
  have hev : ∀ᶠ x : ℕ in atTop, ∀ y K : ℕ, y = ⌈c * (Real.log (2 * (x : ℝ))) ^ 2⌉₊ →
      K = 2 * ⌈(D : ℝ) * (y : ℝ) / Real.log (x : ℝ)⌉₊ + 1 →
      (Nat.primeCounting y : ℝ) ≤ (1 + ε) * y / Real.log y →
      3 ≤ x ∧ (x : ℝ) ^ d < ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k *
        ∑ S ∈ (Icc 1 y).powersetCard k, ∫ t in (x : ℝ)..(2 * (x : ℝ)), Qf (Pt t) S := by
    have hε2pos : 0 < ε ^ 2 := by positivity
    filter_upwards [eventually_ge_atTop 3, ev_log_ge 100, ev_log_ge (4 * (D : ℝ)),
      ev_log_ge ((2 * Real.log 2 + Real.log 2 ^ 2 + 1 / c + 1) / ε),
      ev_log_ge (16 * c / ε ^ 3), ev_log_ge (24 * c + 1), ev_log_ge (2 * (N₀ : ℝ) + 1),
      ev_log_ge (((N₀ : ℝ) + 2) / ε), ev_log_ge (Real.log 2 / d + 1), ev_log_ge (1 / c ^ 2),
      ev_log_ge (Real.log (4 * (1 + ε) / ε) / ε), ev_log_ge (4 / (ε * c)), ev_log_ge (1 / ε),
      ev_log_ge (64 / c), ev_loglog_ge 10, ev_loglog_ge (3136 * Real.sqrt (2 * c) / ε ^ 2),
      ev_loglog_pow 1 200 ε (by norm_num) hε0,
      ev_loglog_pow 1 6 (ε * c) (by norm_num) (mul_pos hε0 hc0),
      ev_loglog_pow 2 2304 (ε ^ 2) (by norm_num) hε2pos,
      ev_loglog_pow 3 1700 (ε ^ 2) (by norm_num) hε2pos] with x hx3 hX1 hX2 hX3 hX4 hX5 hX6
      hX8 hX9 hX10 hX11 hX12 hX13 hX14 hu1 hu2 hu3 hu4 hu5 hu6
    intro y K hy hK hπ
    rw [pow_one] at hu3 hu4
    exact ⟨hx3, discharge c ε G β d D N₀ x y K hc0 hG hG1 hG2 hβ hβ1 hε0 hε1 hε2 hε3 hd hD1 hDc
      hN₀ hx3 hy hK hπ hX1 hX2 hX3 hX4 hX5 hX6 hX8 hX9 hX10 hX11 hX12 hX13 hX14 hu1 hu2 hu3 hu4
      hu5 hu6⟩
  refine ⟨d, D, hd0, hD0, fun N => ?_⟩
  obtain ⟨x, y, hNx, hP, hy, hπ⟩ := exists_good_x c ε hc0 hε0 (by linarith) _ hev N
  obtain ⟨hx3, hmain⟩ := hP y (2 * ⌈(D : ℝ) * (y : ℝ) / Real.log (x : ℝ)⌉₊ + 1) hy rfl hπ
  exact ⟨x, y, _, hNx, hx3, hy, rfl, hmain⟩

end GranvilleH1

end GDevDF

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_variants_granville_R1.H1 := by
  intro c hc0 hc2
  exact GranvilleH1.main_claim c hc0 hc2
