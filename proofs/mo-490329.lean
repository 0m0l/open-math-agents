import OMAStatements.S_mo_490329
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Disproof of uniqueness for a class of non-local linear Cauchy problems (MO 490329)

We disprove the claim by exhibiting explicit positive SVJJ parameters `cexParams`
(with `0 < ρ = 1/2 < 1`, exact martingale jump compensator `μ̄* = (4/3) e - 1 > 0`, and
Feller-accessible degenerate boundary `2 κ_v* θ_v* = 1 < 2 = σ_v²`), horizon `T = 1`, and
bounded `C¹` terminal function `g = 0`, together with two distinct globally bounded classical
solutions of `ℬ^Q f = r f` on `(-∞, 1) × ℝ × (0, ∞)` satisfying `f(1, x, v) = 0`:
the identically zero solution `f₁ = 0` and an explicit strictly positive Laplace-integral
solution
`f₂(t, x, v) = ∫_{(0, ∞)} kern((1 - t) - log((ξ + 1)/ξ)) (ξ + 1)^{-3/2} e^{-1/(ξ+1)} e^{-v ξ} dξ`
with `kern(w) = w³ e^{-w} 1_{w > 0}`. The weight `W(ξ) = (ξ + 1)^{-3/2} e^{-1/(ξ+1)}` solves
the exact first-order adjoint ODE `d/dξ ((ξ² + ξ) W(ξ)) = ((1/2) ξ + 2 - (ξ + 1)⁻¹) W(ξ)`, so
integration by parts on `(0, ∞)` cancels both the degenerate local diffusion/drift terms and
the non-local SVJJ jump integral `λ* ∫ (f₂(t, x + zˣ, v + zᵛ) - f₂(t, x, v)) p*(zˣ, zᵛ) dz`.
-/

namespace MO490329Disproof

open Filter MeasureTheory Set Topology
open OMA.S_mo_490329

/-! ## Concrete valid SVJJ parameters -/

noncomputable def cexParams : Params where
  r := 1
  q := 1
  lamStar := 1
  muBarStar := 4 / 3 * Real.exp 1 - 1
  kappaV := 1
  thetaV := 1 / 2
  rho := 1 / 2
  sigmaV := Real.sqrt 2
  sigmaS := 1
  muV := 1
  muS := 1 / 2
  rhoJ := 1 / 4

lemma cexParams_isValid : cexParams.IsValid := by
  have hexp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  dsimp only [Params.IsValid, cexParams]
  refine ⟨by norm_num, by norm_num, by norm_num, by linarith, by norm_num, by norm_num,
    by norm_num, by norm_num, hsqrt, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma isBoundedC1_zero : IsBoundedC1 (fun _ : ℝ × ℝ => (0 : ℝ)) :=
  ⟨contDiffOn_const, 0, fun _ _ _ => by simp⟩

/-! ## Trivial zero classical solution -/

lemma isClassicalSolution_zero :
    IsClassicalSolution cexParams 1 (fun _ => 0) (fun _ _ _ => 0) := by
  refine ⟨continuousOn_const, ⟨0, fun _ _ _ _ _ => by simp⟩,
    fun _ _ _ => differentiableOn_const 0,
    fun _ _ => contDiffOn_const, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => rfl⟩
  · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ × ℝ => (0 : ℝ)) (openDomain 1))
  · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ × ℝ => (0 : ℝ)) (openDomain 1))
  · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ × ℝ => (0 : ℝ)) (openDomain 1))
  · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ × ℝ => (0 : ℝ)) (openDomain 1))
  · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ × ℝ => (0 : ℝ)) (openDomain 1))
  · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ × ℝ => (0 : ℝ)) (openDomain 1))
  · intro _ _ _ _ _
    simp
  · intro t x v _ _
    simp [opBQ]

/-! ## Elementary kernel `kern`, phase `aFun`, and adjoint ODE weight `weight` -/

noncomputable def kern (w : ℝ) : ℝ :=
  if 0 < w then w ^ 3 * Real.exp (-w) else 0

noncomputable def kern' (w : ℝ) : ℝ :=
  if 0 < w then (3 * w ^ 2 - w ^ 3) * Real.exp (-w) else 0

lemma kern_of_nonpos {w : ℝ} (hw : w ≤ 0) : kern w = 0 :=
  if_neg (not_lt.mpr hw)

lemma kern'_of_nonpos {w : ℝ} (hw : w ≤ 0) : kern' w = 0 :=
  if_neg (not_lt.mpr hw)

lemma kern_nonneg (w : ℝ) : 0 ≤ kern w := by
  unfold kern
  split_ifs with hw
  · exact mul_nonneg (pow_nonneg hw.le 3) (Real.exp_nonneg _)
  · exact le_rfl

lemma pow_two_mul_exp_neg_le (w : ℝ) (hw : 0 ≤ w) : w ^ 2 * Real.exp (-w) ≤ 2 := by
  have hsum := Real.sum_le_exp_of_nonneg hw 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have hle : w ^ 2 ≤ 2 * Real.exp w := by linarith
  calc
    w ^ 2 * Real.exp (-w) ≤ 2 * Real.exp w * Real.exp (-w) :=
      mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
    _ = 2 * (Real.exp w * Real.exp (-w)) := by ring
    _ = 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

lemma pow_three_mul_exp_neg_le (w : ℝ) (hw : 0 ≤ w) : w ^ 3 * Real.exp (-w) ≤ 6 := by
  have hsum := Real.sum_le_exp_of_nonneg hw 4
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have hsq : 0 ≤ w ^ 2 := sq_nonneg w
  have hle : w ^ 3 ≤ 6 * Real.exp w := by linarith
  calc
    w ^ 3 * Real.exp (-w) ≤ 6 * Real.exp w * Real.exp (-w) :=
      mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
    _ = 6 * (Real.exp w * Real.exp (-w)) := by ring
    _ = 6 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

lemma kern_le_six (w : ℝ) : kern w ≤ 6 := by
  unfold kern
  split_ifs with hw
  · exact pow_three_mul_exp_neg_le w hw.le
  · norm_num

lemma abs_kern_le_six (w : ℝ) : |kern w| ≤ 6 := by
  rw [abs_of_nonneg (kern_nonneg w)]
  exact kern_le_six w

lemma kern_le_cube {w : ℝ} (hw : 0 ≤ w) : kern w ≤ w ^ 3 := by
  unfold kern
  split_ifs with hpos
  · have hexp : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc
      w ^ 3 * Real.exp (-w) ≤ w ^ 3 * 1 := mul_le_mul_of_nonneg_left hexp (pow_nonneg hw 3)
      _ = w ^ 3 := mul_one _
  · exact pow_nonneg hw 3

lemma abs_kern'_le_twelve (w : ℝ) : |kern' w| ≤ 12 := by
  unfold kern'
  split_ifs with hw
  · have h2 := pow_two_mul_exp_neg_le w hw.le
    have h3 := pow_three_mul_exp_neg_le w hw.le
    have hnn2 : 0 ≤ w ^ 2 * Real.exp (-w) := mul_nonneg (sq_nonneg w) (Real.exp_nonneg _)
    have hnn3 : 0 ≤ w ^ 3 * Real.exp (-w) := mul_nonneg (pow_nonneg hw.le 3) (Real.exp_nonneg _)
    have hrew : (3 * w ^ 2 - w ^ 3) * Real.exp (-w) =
        3 * (w ^ 2 * Real.exp (-w)) - w ^ 3 * Real.exp (-w) := by ring
    rw [hrew, abs_le]
    constructor <;> linarith
  · norm_num

lemma hasDerivAt_kern (w : ℝ) : HasDerivAt kern (kern' w) w := by
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · have heq : kern =ᶠ[nhds w] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hw] with s hs
      exact if_neg (not_lt.mpr (le_of_lt hs))
    simpa [kern'_of_nonpos hw.le] using (hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [kern'_of_nonpos le_rfl, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun t : ℝ => t ^ 2) (fun t => ?_) ?_
    · rw [smul_eq_mul, zero_add, kern_of_nonpos le_rfl, sub_zero]
      unfold kern
      split_ifs with ht
      · have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hrew : t⁻¹ * (t ^ 3 * Real.exp (-t)) = t ^ 2 * Real.exp (-t) := by
          field_simp [ht.ne']
        rw [hrew, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_nonneg _))]
        calc
          t ^ 2 * Real.exp (-t) ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left hexp (sq_nonneg t)
          _ = t ^ 2 := mul_one _
      · rw [mul_zero, norm_zero]
        exact sq_nonneg t
    · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · have hfn : HasDerivAt (fun s : ℝ => s ^ 3 * Real.exp (-s))
        ((3 * w ^ 2 - w ^ 3) * Real.exp (-w)) w := by
      have h1 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * w ^ 2) w := by
        simpa using (hasDerivAt_pow 3 w)
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-w)) w :=
        ((hasDerivAt_neg w).exp).congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by ring)
    have heq : kern =ᶠ[nhds w] fun s : ℝ => s ^ 3 * Real.exp (-s) := by
      filter_upwards [Ioi_mem_nhds hw] with s hs
      exact if_pos hs
    simpa [kern', if_pos hw] using hfn.congr_of_eventuallyEq heq

lemma continuous_kern : Continuous kern :=
  continuous_iff_continuousAt.mpr fun w => (hasDerivAt_kern w).continuousAt

lemma continuous_kern' : Continuous kern' := by
  rw [continuous_iff_continuousAt]
  intro w
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · have heq : kern' =ᶠ[nhds w] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hw] with s hs
      exact if_neg (not_lt.mpr (le_of_lt hs))
    exact continuousAt_const.congr heq.symm
  · rw [ContinuousAt, kern'_of_nonpos le_rfl]
    refine squeeze_zero_norm (f := kern') (a := fun s : ℝ => 3 * s ^ 2 + |s| ^ 3) (fun s => ?_) ?_
    · simp only [kern']
      split_ifs with hs
      · have hexp : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have htri : |3 * s ^ 2 - s ^ 3| ≤ 3 * s ^ 2 + |s| ^ 3 := by
          rw [abs_of_pos hs, abs_le]
          have h1 : 0 ≤ s ^ 2 := sq_nonneg s
          have h2 : 0 ≤ s ^ 3 := pow_nonneg hs.le 3
          constructor <;> linarith
        calc
          |3 * s ^ 2 - s ^ 3| * Real.exp (-s) ≤ |3 * s ^ 2 - s ^ 3| * 1 :=
            mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
          _ = |3 * s ^ 2 - s ^ 3| := mul_one _
          _ ≤ 3 * s ^ 2 + |s| ^ 3 := htri
      · rw [norm_zero]
        positivity
    · have hc : Continuous (fun s : ℝ => 3 * s ^ 2 + |s| ^ 3) :=
        (continuous_const.mul (continuous_pow 2)).add (continuous_abs.pow 3)
      simpa using hc.tendsto 0
  · have hc : Continuous (fun s : ℝ => (3 * s ^ 2 - s ^ 3) * Real.exp (-s)) :=
      ((continuous_const.mul (continuous_pow 2)).sub (continuous_pow 3)).mul
        (Real.continuous_exp.comp continuous_neg)
    have heq : kern' =ᶠ[nhds w] fun s : ℝ => (3 * s ^ 2 - s ^ 3) * Real.exp (-s) := by
      filter_upwards [Ioi_mem_nhds hw] with s hs
      exact if_pos hs
    exact (hc.continuousAt (x := w)).congr heq.symm

noncomputable def aFun (ξ : ℝ) : ℝ :=
  Real.log ((ξ + 1) / ξ)

lemma aFun_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < aFun ξ := by
  refine Real.log_pos ?_
  rw [one_lt_div hξ]
  linarith

lemma continuousOn_aFun : ContinuousOn aFun (Ioi 0) := by
  intro ξ hξ
  have hξ' : 0 < ξ := hξ
  have hdiv : ContinuousAt (fun s : ℝ => (s + 1) / s) ξ :=
    (continuousAt_id.add continuousAt_const).div continuousAt_id hξ'.ne'
  have hpos : (ξ + 1) / ξ ≠ 0 := (div_pos (by linarith) hξ').ne'
  exact ContinuousAt.comp_continuousWithinAt (f := fun s : ℝ => (s + 1) / s)
    (Real.continuousAt_log hpos) hdiv.continuousWithinAt

lemma hasDerivAt_aFun {ξ : ℝ} (hξ : 0 < ξ) : HasDerivAt aFun (-(ξ ^ 2 + ξ)⁻¹) ξ := by
  have h1 : HasDerivAt (fun s : ℝ => s + 1) 1 ξ := (hasDerivAt_id ξ).add_const 1
  have h1p : 0 < ξ + 1 := by linarith
  have hl1 : HasDerivAt (fun s : ℝ => Real.log (s + 1)) (ξ + 1)⁻¹ ξ :=
    (h1.log h1p.ne').congr_deriv (by field_simp [h1p.ne'])
  have hl2 : HasDerivAt Real.log ξ⁻¹ ξ := Real.hasDerivAt_log hξ.ne'
  have hlog : HasDerivAt (fun s : ℝ => Real.log (s + 1) - Real.log s)
      ((ξ + 1)⁻¹ - ξ⁻¹) ξ := hl1.sub hl2
  have heq : aFun =ᶠ[nhds ξ] fun s : ℝ => Real.log (s + 1) - Real.log s := by
    filter_upwards [Ioi_mem_nhds hξ] with s hs
    have hsp : 0 < s := hs
    exact Real.log_div (by linarith) hsp.ne'
  refine (hlog.congr_of_eventuallyEq heq).congr_deriv ?_
  have hprod : ξ ^ 2 + ξ = ξ * (ξ + 1) := by ring
  rw [hprod]
  field_simp [hξ.ne', h1p.ne']
  ring

lemma tau_sub_aFun_nonpos {τ ξ : ℝ} (hτ : 0 < τ) (hξ : 0 < ξ)
    (hle : ξ ≤ (2 * (Real.exp τ - 1))⁻¹) : τ - aFun ξ ≤ 0 := by
  have hexp1 : 0 < Real.exp τ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hτ)
  have hinv : 2 * (Real.exp τ - 1) ≤ ξ⁻¹ := by
    have := one_div_le_one_div_of_le hξ hle
    simpa [one_div] using this
  have hdiv : (ξ + 1) / ξ = 1 + ξ⁻¹ := by field_simp [hξ.ne']
  have hge : Real.exp τ ≤ (ξ + 1) / ξ := by rw [hdiv]; linarith
  have hlog : τ ≤ aFun ξ := by
    unfold aFun
    rw [← Real.log_exp τ]
    exact Real.log_le_log (Real.exp_pos τ) hge
  linarith

noncomputable def weight (ξ : ℝ) : ℝ :=
  (ξ + 1) ^ (-(3 : ℝ) / 2) * Real.exp (-(ξ + 1)⁻¹)

lemma weight_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < weight ξ :=
  mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)

lemma weight_le {ξ : ℝ} (hξ : 0 < ξ) : weight ξ ≤ (ξ + 1) ^ (-(3 : ℝ) / 2) := by
  have h1 : 0 < ξ + 1 := by linarith
  have hexp : Real.exp (-(ξ + 1)⁻¹) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr h1.le))
  calc
    weight ξ ≤ (ξ + 1) ^ (-(3 : ℝ) / 2) * 1 :=
      mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg h1.le _)
    _ = (ξ + 1) ^ (-(3 : ℝ) / 2) := mul_one _

lemma continuousOn_weight : ContinuousOn weight (Ioi 0) := by
  intro ξ hξ
  have h1 : (0 : ℝ) < ξ + 1 := by linarith [show (0 : ℝ) < ξ from hξ]
  have hc1 : ContinuousAt (fun s : ℝ => (s + 1) ^ (-(3 : ℝ) / 2)) ξ :=
    (continuousAt_id.add continuousAt_const).rpow_const (Or.inl h1.ne')
  have hc2 : ContinuousAt (fun s : ℝ => Real.exp (-(s + 1)⁻¹)) ξ :=
    Real.continuous_exp.continuousAt.comp ((continuousAt_id.add continuousAt_const).inv₀ h1.ne').neg
  exact (hc1.mul hc2).continuousWithinAt

/-- The exact first-order adjoint ODE for `weight`. -/
lemma hasDerivAt_quad_mul_weight {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (fun s : ℝ => (s ^ 2 + s) * weight s)
      (((1 / 2) * ξ + 2 - (ξ + 1)⁻¹) * weight ξ) ξ := by
  have h1 : 0 < ξ + 1 := by linarith
  have hd_lin : HasDerivAt (fun s : ℝ => s + 1) 1 ξ := (hasDerivAt_id ξ).add_const 1
  have hd_q : HasDerivAt (fun s : ℝ => s ^ 2 + s) (2 * ξ + 1) ξ := by
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * ξ) ξ :=
      (hasDerivAt_pow 2 ξ).congr_deriv (by ring)
    exact hsq.add (hasDerivAt_id' ξ)
  have hd_rp : HasDerivAt (fun s : ℝ => (s + 1) ^ (-(3 : ℝ) / 2))
      ((-(3 : ℝ) / 2) * (ξ + 1) ^ (-(3 : ℝ) / 2) * (ξ + 1)⁻¹) ξ := by
    refine (hd_lin.rpow_const (p := -(3 : ℝ) / 2) (Or.inl h1.ne')).congr_deriv ?_
    rw [Real.rpow_sub h1, Real.rpow_one, div_eq_mul_inv]
    ring
  have hd_inv : HasDerivAt (fun s : ℝ => -(s + 1)⁻¹) (((ξ + 1) ^ 2)⁻¹) ξ := by
    have hi : HasDerivAt (fun s : ℝ => (s + 1)⁻¹) (-((ξ + 1) ^ 2)⁻¹) ξ :=
      (hd_lin.inv h1.ne').congr_deriv (by ring)
    exact hi.neg.congr_deriv (by ring)
  have hd_exp : HasDerivAt (fun s : ℝ => Real.exp (-(s + 1)⁻¹))
      (Real.exp (-(ξ + 1)⁻¹) * ((ξ + 1) ^ 2)⁻¹) ξ := hd_inv.exp
  have hd_w : HasDerivAt weight
      ((-(3 : ℝ) / 2 * (ξ + 1)⁻¹ + ((ξ + 1) ^ 2)⁻¹) * weight ξ) ξ :=
    (hd_rp.mul hd_exp).congr_deriv (by unfold weight; ring)
  refine (hd_q.mul hd_w).congr_deriv ?_
  have hne : ξ + 1 ≠ 0 := h1.ne'
  field_simp [hne]
  ring

/-! ## Elementary improper integrals and domination bounds on `(0, ∞)` -/

lemma hasDerivAt_rpow_antideriv {ξ : ℝ} (hξ : 0 ≤ ξ) :
    HasDerivAt (fun s : ℝ => -2 * (s + 1) ^ (-(1 : ℝ) / 2))
      ((ξ + 1) ^ (-(3 : ℝ) / 2)) ξ := by
  have h1 : 0 < ξ + 1 := by linarith
  have hr := ((hasDerivAt_id ξ).add_const 1).rpow_const (p := -(1 : ℝ) / 2) (Or.inl h1.ne')
  refine (hr.const_mul (-2)).congr_deriv ?_
  have hexp : -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 := by norm_num
  dsimp only [id]
  rw [hexp]
  ring

lemma tendsto_rpow_antideriv :
    Tendsto (fun s : ℝ => -2 * (s + 1) ^ (-(1 : ℝ) / 2)) atTop (nhds 0) := by
  have h1 : Tendsto (fun s : ℝ => (s + 1) ^ (-(1 : ℝ) / 2)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_id) |> fun h => by
        convert h using 2
        norm_num
  simpa using h1.const_mul (-2)

lemma integrableOn_rpow_neg_three_halves :
    IntegrableOn (fun ξ : ℝ => (ξ + 1) ^ (-(3 : ℝ) / 2)) (Ioi 0) volume := by
  refine integrableOn_Ioi_deriv_of_nonneg
    ((continuousAt_const.mul ((continuousAt_id.add continuousAt_const).rpow_const
      (Or.inl (by norm_num)))).continuousWithinAt)
    (fun ξ hξ => hasDerivAt_rpow_antideriv (le_of_lt hξ))
    (fun ξ hξ => Real.rpow_nonneg (by linarith [show (0 : ℝ) < ξ from hξ]) _)
    tendsto_rpow_antideriv

lemma integral_rpow_neg_three_halves :
    ∫ ξ : ℝ in Ioi 0, (ξ + 1) ^ (-(3 : ℝ) / 2) = 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    ((continuousAt_const.mul ((continuousAt_id.add continuousAt_const).rpow_const
      (Or.inl (by norm_num)))).continuousWithinAt)
    (fun ξ hξ => hasDerivAt_rpow_antideriv (le_of_lt hξ))
    integrableOn_rpow_neg_three_halves
    tendsto_rpow_antideriv
  simpa using h

lemma integrableOn_const_mul_rpow (C : ℝ) :
    IntegrableOn (fun ξ : ℝ => C * (ξ + 1) ^ (-(3 : ℝ) / 2)) (Ioi 0) volume :=
  integrableOn_rpow_neg_three_halves.const_mul C

lemma hasDerivAt_exp_antideriv {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    HasDerivAt (fun s : ℝ => -a⁻¹ * Real.exp (-a * s)) (Real.exp (-a * ξ)) ξ := by
  have hlin : HasDerivAt (fun s : ℝ => -a * s) (-a) ξ :=
    ((hasDerivAt_id' ξ).const_mul (-a)).congr_deriv (by ring)
  exact (hlin.exp.const_mul (-a⁻¹)).congr_deriv (by field_simp [ha.ne'])

lemma tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ => Real.exp (-a * s)) atTop (nhds 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have h : Tendsto (fun s : ℝ => a * s) atTop atTop :=
    Filter.Tendsto.const_mul_atTop ha tendsto_id
  have hfn : (fun s : ℝ => -a * s) = fun s : ℝ => -(a * s) := by ext s; ring
  change Tendsto (fun s : ℝ => -a * s) atTop atBot
  rw [hfn]
  exact tendsto_neg_atTop_atBot.comp h

lemma integrableOn_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun ξ : ℝ => Real.exp (-a * ξ)) (Ioi 0) volume := by
  have hcont : Continuous (fun s : ℝ => -a⁻¹ * Real.exp (-a * s)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have htend : Tendsto (fun s : ℝ => -a⁻¹ * Real.exp (-a * s)) atTop (nhds 0) := by
    simpa using (tendsto_exp_neg_mul_atTop ha).const_mul (-a⁻¹)
  exact integrableOn_Ioi_deriv_of_nonneg hcont.continuousAt.continuousWithinAt
    (fun ξ _ => hasDerivAt_exp_antideriv ha ξ) (fun ξ _ => (Real.exp_pos _).le) htend

lemma integral_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ ξ : ℝ in Ioi 0, Real.exp (-a * ξ) = a⁻¹ := by
  have hcont : Continuous (fun s : ℝ => -a⁻¹ * Real.exp (-a * s)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have htend : Tendsto (fun s : ℝ => -a⁻¹ * Real.exp (-a * s)) atTop (nhds 0) := by
    simpa using (tendsto_exp_neg_mul_atTop ha).const_mul (-a⁻¹)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousAt.continuousWithinAt
    (fun ξ _ => hasDerivAt_exp_antideriv ha ξ) (integrableOn_exp_neg_mul ha) htend
  simpa using h

lemma mul_exp_neg_le {c ξ : ℝ} (hc : 0 < c) :
    ξ * Real.exp (-c * ξ) ≤ (2 / c) * Real.exp (-(c / 2) * ξ) := by
  have hle : c / 2 * ξ ≤ Real.exp (c / 2 * ξ) :=
    le_trans (by linarith) (Real.add_one_le_exp (c / 2 * ξ))
  have hξle : ξ ≤ (2 / c) * Real.exp (c / 2 * ξ) := by
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 / c)
    have hlhs : 2 / c * (c / 2 * ξ) = ξ := by field_simp [hc.ne']
    rwa [hlhs] at hmul
  calc
    ξ * Real.exp (-c * ξ) ≤ 2 / c * Real.exp (c / 2 * ξ) * Real.exp (-c * ξ) :=
      mul_le_mul_of_nonneg_right hξle (Real.exp_nonneg _)
    _ = 2 / c * (Real.exp (c / 2 * ξ) * Real.exp (-c * ξ)) := by ring
    _ = 2 / c * Real.exp (-(c / 2) * ξ) := by
      rw [← Real.exp_add]
      congr 2
      ring

lemma sq_mul_exp_neg_le {c ξ : ℝ} (hc : 0 < c) (hξ : 0 ≤ ξ) :
    ξ ^ 2 * Real.exp (-c * ξ) ≤ (8 / c ^ 2) * Real.exp (-(c / 2) * ξ) := by
  have h2 := pow_two_mul_exp_neg_le (c / 2 * ξ) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 / c ^ 2)
  have hlhs : 4 / c ^ 2 * ((c / 2 * ξ) ^ 2 * Real.exp (-(c / 2 * ξ))) =
      ξ ^ 2 * Real.exp (-(c / 2) * ξ) := by
    have harg : -(c / 2 * ξ) = -(c / 2) * ξ := by ring
    rw [harg]
    field_simp [hc.ne']
    ring
  rw [hlhs] at hmul
  have hsplit : -c * ξ = -(c / 2) * ξ + -(c / 2) * ξ := by ring
  rw [hsplit, Real.exp_add, ← mul_assoc]
  calc
    ξ ^ 2 * Real.exp (-(c / 2) * ξ) * Real.exp (-(c / 2) * ξ)
      ≤ (4 / c ^ 2 * 2) * Real.exp (-(c / 2) * ξ) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)
    _ = 8 / c ^ 2 * Real.exp (-(c / 2) * ξ) := by ring

lemma integrableOn_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun ξ : ℝ => ξ * Real.exp (-c * ξ)) (Ioi 0) volume := by
  have hdom : IntegrableOn (fun ξ : ℝ => 2 / c * Real.exp (-(c / 2) * ξ)) (Ioi 0) volume :=
    (integrableOn_exp_neg_mul (half_pos hc)).const_mul (2 / c)
  have hcont : ContinuousOn (fun ξ : ℝ => ξ * Real.exp (-c * ξ)) (Ioi 0) :=
    (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  have hξ' : 0 < ξ := hξ
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hξ'.le (Real.exp_nonneg _))]
  exact mul_exp_neg_le hc

lemma integrableOn_sq_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun ξ : ℝ => ξ ^ 2 * Real.exp (-c * ξ)) (Ioi 0) volume := by
  have hdom : IntegrableOn (fun ξ : ℝ => 8 / c ^ 2 * Real.exp (-(c / 2) * ξ)) (Ioi 0) volume :=
    (integrableOn_exp_neg_mul (half_pos hc)).const_mul (8 / c ^ 2)
  have hcont : ContinuousOn (fun ξ : ℝ => ξ ^ 2 * Real.exp (-c * ξ)) (Ioi 0) :=
    ((continuous_pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  have hξ' : 0 < ξ := hξ
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg ξ) (Real.exp_nonneg _))]
  exact sq_mul_exp_neg_le hc hξ'.le

/-! ## Explicit Laplace-integral solution `uSol` and its partial derivatives -/

noncomputable def igd (τ v ξ : ℝ) : ℝ :=
  kern (τ - aFun ξ) * weight ξ * Real.exp (-v * ξ)

noncomputable def igdTau (τ v ξ : ℝ) : ℝ :=
  kern' (τ - aFun ξ) * weight ξ * Real.exp (-v * ξ)

noncomputable def igdV (τ v ξ : ℝ) : ℝ :=
  kern (τ - aFun ξ) * weight ξ * (-ξ) * Real.exp (-v * ξ)

noncomputable def igdVV (τ v ξ : ℝ) : ℝ :=
  kern (τ - aFun ξ) * weight ξ * ξ ^ 2 * Real.exp (-v * ξ)

noncomputable def uSol (τ v : ℝ) : ℝ :=
  if 0 < τ ∧ 0 < v then ∫ ξ : ℝ in Ioi 0, igd τ v ξ else 0

noncomputable def fSol (t _x v : ℝ) : ℝ :=
  uSol (1 - t) v

lemma continuousOn_igd (τ v : ℝ) : ContinuousOn (igd τ v) (Ioi 0) :=
  ((continuous_kern.comp_continuousOn (continuousOn_const.sub continuousOn_aFun)).mul
    continuousOn_weight).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn

lemma continuousOn_igdTau (τ v : ℝ) : ContinuousOn (igdTau τ v) (Ioi 0) :=
  ((continuous_kern'.comp_continuousOn (continuousOn_const.sub continuousOn_aFun)).mul
    continuousOn_weight).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn

lemma continuousOn_igdV (τ v : ℝ) : ContinuousOn (igdV τ v) (Ioi 0) :=
  (((continuous_kern.comp_continuousOn (continuousOn_const.sub continuousOn_aFun)).mul
    continuousOn_weight).mul continuous_neg.continuousOn).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn

lemma continuousOn_igdVV (τ v : ℝ) : ContinuousOn (igdVV τ v) (Ioi 0) :=
  (((continuous_kern.comp_continuousOn (continuousOn_const.sub continuousOn_aFun)).mul
    continuousOn_weight).mul (continuous_pow 2).continuousOn).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn

lemma norm_igd_le {v ξ : ℝ} (hv : 0 ≤ v) (hξ : 0 < ξ) (τ : ℝ) :
    ‖igd τ v ξ‖ ≤ 6 * (ξ + 1) ^ (-(3 : ℝ) / 2) := by
  unfold igd
  have h1 : 0 ≤ kern (τ - aFun ξ) := kern_nonneg _
  have h2 : 0 ≤ weight ξ := (weight_pos hξ).le
  have h3 : Real.exp (-v * ξ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg h1 h2) (Real.exp_nonneg _))]
  calc
    kern (τ - aFun ξ) * weight ξ * Real.exp (-v * ξ)
      ≤ kern (τ - aFun ξ) * weight ξ * 1 :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg h1 h2)
    _ = kern (τ - aFun ξ) * weight ξ := mul_one _
    _ ≤ 6 * (ξ + 1) ^ (-(3 : ℝ) / 2) :=
        mul_le_mul (kern_le_six _) (weight_le hξ) h2 (by norm_num)

lemma norm_igdTau_le {v ξ : ℝ} (hv : 0 ≤ v) (hξ : 0 < ξ) (τ : ℝ) :
    ‖igdTau τ v ξ‖ ≤ 12 * (ξ + 1) ^ (-(3 : ℝ) / 2) := by
  unfold igdTau
  have h2 : 0 ≤ weight ξ := (weight_pos hξ).le
  have h3 : Real.exp (-v * ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h2, abs_of_pos (Real.exp_pos _)]
  calc
    |kern' (τ - aFun ξ)| * weight ξ * Real.exp (-v * ξ)
      ≤ |kern' (τ - aFun ξ)| * weight ξ * 1 :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (abs_nonneg _) h2)
    _ = |kern' (τ - aFun ξ)| * weight ξ := mul_one _
    _ ≤ 12 * (ξ + 1) ^ (-(3 : ℝ) / 2) :=
        mul_le_mul (abs_kern'_le_twelve _) (weight_le hξ) h2 (by norm_num)

lemma weight_le_one {ξ : ℝ} (hξ : 0 < ξ) : weight ξ ≤ 1 := by
  have h1 : 1 ≤ ξ + 1 := by linarith
  exact le_trans (weight_le hξ) (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num))

lemma norm_igdV_le {c v ξ : ℝ} (hcv : c ≤ v) (hξ : 0 < ξ) (τ : ℝ) :
    ‖igdV τ v ξ‖ ≤ 6 * (ξ * Real.exp (-c * ξ)) := by
  unfold igdV
  have h1 : 0 ≤ kern (τ - aFun ξ) := kern_nonneg _
  have h2 : 0 ≤ weight ξ := (weight_pos hξ).le
  have hexp : Real.exp (-v * ξ) ≤ Real.exp (-c * ξ) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hkw : kern (τ - aFun ξ) * weight ξ ≤ 6 := by
    simpa using mul_le_mul (kern_le_six _) (weight_le_one hξ) h2 (by norm_num)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2,
    abs_neg, abs_of_pos hξ, abs_of_pos (Real.exp_pos _)]
  calc
    kern (τ - aFun ξ) * weight ξ * ξ * Real.exp (-v * ξ)
      ≤ 6 * ξ * Real.exp (-c * ξ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hkw hξ.le) hexp
          (Real.exp_nonneg _) (by positivity)
    _ = 6 * (ξ * Real.exp (-c * ξ)) := by ring

lemma norm_igdVV_le {c v ξ : ℝ} (hcv : c ≤ v) (hξ : 0 < ξ) (τ : ℝ) :
    ‖igdVV τ v ξ‖ ≤ 6 * (ξ ^ 2 * Real.exp (-c * ξ)) := by
  unfold igdVV
  have h1 : 0 ≤ kern (τ - aFun ξ) := kern_nonneg _
  have h2 : 0 ≤ weight ξ := (weight_pos hξ).le
  have hexp : Real.exp (-v * ξ) ≤ Real.exp (-c * ξ) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hkw : kern (τ - aFun ξ) * weight ξ ≤ 6 := by
    simpa using mul_le_mul (kern_le_six _) (weight_le_one hξ) h2 (by norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) (sq_nonneg ξ)) (Real.exp_nonneg _))]
  calc
    kern (τ - aFun ξ) * weight ξ * ξ ^ 2 * Real.exp (-v * ξ)
      ≤ 6 * ξ ^ 2 * Real.exp (-c * ξ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hkw (sq_nonneg ξ)) hexp
          (Real.exp_nonneg _) (by positivity)
    _ = 6 * (ξ ^ 2 * Real.exp (-c * ξ)) := by ring

lemma integrableOn_igd (τ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    IntegrableOn (igd τ v) (Ioi 0) volume := by
  refine (integrableOn_const_mul_rpow 6).mono'
    ((continuousOn_igd τ v).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  exact norm_igd_le hv hξ τ

lemma integrableOn_igdTau (τ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    IntegrableOn (igdTau τ v) (Ioi 0) volume := by
  refine (integrableOn_const_mul_rpow 12).mono'
    ((continuousOn_igdTau τ v).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  exact norm_igdTau_le hv hξ τ

lemma integrableOn_igdV (τ : ℝ) {v : ℝ} (hv : 0 < v) :
    IntegrableOn (igdV τ v) (Ioi 0) volume := by
  refine ((integrableOn_mul_exp_neg hv).const_mul 6).mono'
    ((continuousOn_igdV τ v).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  exact norm_igdV_le le_rfl hξ τ

lemma integrableOn_igdVV (τ : ℝ) {v : ℝ} (hv : 0 < v) :
    IntegrableOn (igdVV τ v) (Ioi 0) volume := by
  refine ((integrableOn_sq_mul_exp_neg hv).const_mul 6).mono'
    ((continuousOn_igdVV τ v).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  exact norm_igdVV_le le_rfl hξ τ

/-! ## Global bounds, strict positivity, and continuity up to `t = 1` -/

lemma uSol_nonneg (τ v : ℝ) : 0 ≤ uSol τ v := by
  unfold uSol
  split_ifs with h
  · refine setIntegral_nonneg measurableSet_Ioi fun ξ hξ => ?_
    exact mul_nonneg (mul_nonneg (kern_nonneg _) (weight_pos hξ).le) (Real.exp_nonneg _)
  · exact le_rfl

lemma uSol_le_twelve (τ v : ℝ) : uSol τ v ≤ 12 := by
  unfold uSol
  split_ifs with h
  · calc
      ∫ ξ : ℝ in Ioi 0, igd τ v ξ
        ≤ ∫ ξ : ℝ in Ioi 0, 6 * (ξ + 1) ^ (-(3 : ℝ) / 2) := by
          refine setIntegral_mono_on (integrableOn_igd τ h.2.le)
            (integrableOn_const_mul_rpow 6) measurableSet_Ioi fun ξ hξ => ?_
          exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using norm_igd_le h.2.le hξ τ)
      _ = 6 * ∫ ξ : ℝ in Ioi 0, (ξ + 1) ^ (-(3 : ℝ) / 2) := integral_const_mul _ _
      _ = 12 := by rw [integral_rpow_neg_three_halves]; norm_num
  · norm_num

lemma uSol_le_two_mul_cube {τ : ℝ} (hτ : 0 ≤ τ) (v : ℝ) : uSol τ v ≤ 2 * τ ^ 3 := by
  unfold uSol
  split_ifs with h
  · calc
      ∫ ξ : ℝ in Ioi 0, igd τ v ξ
        ≤ ∫ ξ : ℝ in Ioi 0, τ ^ 3 * (ξ + 1) ^ (-(3 : ℝ) / 2) := by
          refine setIntegral_mono_on (integrableOn_igd τ h.2.le)
            (integrableOn_const_mul_rpow (τ ^ 3)) measurableSet_Ioi fun ξ hξ => ?_
          unfold igd
          have hk : kern (τ - aFun ξ) ≤ τ ^ 3 := by
            by_cases hpos : 0 < τ - aFun ξ
            · have ha : 0 < aFun ξ := aFun_pos hξ
              have hlt : τ - aFun ξ ≤ τ := by linarith
              exact le_trans (kern_le_cube hpos.le)
                (pow_le_pow_left₀ hpos.le hlt 3)
            · rw [kern_of_nonpos (not_lt.mp hpos)]
              exact pow_nonneg hτ 3
          have hw : 0 ≤ weight ξ := (weight_pos hξ).le
          have hexp : Real.exp (-v * ξ) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [h.2, show (0 : ℝ) < ξ from hξ])
          calc
            kern (τ - aFun ξ) * weight ξ * Real.exp (-v * ξ)
              ≤ kern (τ - aFun ξ) * weight ξ * 1 :=
                mul_le_mul_of_nonneg_left hexp (mul_nonneg (kern_nonneg _) hw)
            _ = kern (τ - aFun ξ) * weight ξ := mul_one _
            _ ≤ τ ^ 3 * (ξ + 1) ^ (-(3 : ℝ) / 2) :=
                mul_le_mul hk (weight_le hξ) hw (pow_nonneg hτ 3)
      _ = τ ^ 3 * ∫ ξ : ℝ in Ioi 0, (ξ + 1) ^ (-(3 : ℝ) / 2) := integral_const_mul _ _
      _ = 2 * τ ^ 3 := by rw [integral_rpow_neg_three_halves]; ring
  · positivity

lemma fSol_zero_zero_one_pos : 0 < fSol 0 0 1 := by
  have hdef : fSol 0 0 1 = ∫ ξ : ℝ in Ioi 0, igd 1 1 ξ := by
    simp [fSol, uSol]
  rw [hdef, setIntegral_pos_iff_support_of_nonneg_ae
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      exact mul_nonneg (mul_nonneg (kern_nonneg _) (weight_pos hξ).le) (Real.exp_nonneg _))
    (integrableOn_igd 1 zero_le_one)]
  have hsub : Ioi (2 : ℝ) ⊆ Function.support (igd 1 1) ∩ Ioi 0 := by
    intro ξ hξ
    have hξ2 : (2 : ℝ) < ξ := hξ
    have hξ0 : (0 : ℝ) < ξ := by linarith
    refine ⟨Function.mem_support.mpr ?_, hξ0⟩
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hdiv : (ξ + 1) / ξ < Real.exp 1 := by
      rw [div_lt_iff₀ hξ0]
      have hmul : 2 * ξ ≤ Real.exp 1 * ξ := mul_le_mul_of_nonneg_right h2e hξ0.le
      linarith
    have ha : aFun ξ < 1 := by
      unfold aFun
      simpa only [Real.log_exp] using Real.log_lt_log (div_pos (by linarith) hξ0) hdiv
    have hpos : 0 < 1 - aFun ξ := by linarith
    have hk : 0 < kern (1 - aFun ξ) := by
      rw [kern, if_pos hpos]
      exact mul_pos (pow_pos hpos 3) (Real.exp_pos _)
    exact (mul_pos (mul_pos hk (weight_pos hξ0)) (Real.exp_pos _)).ne'
  have hvol : (0 : ENNReal) < volume (Ioi (2 : ℝ)) := by simp [Real.volume_Ioi]
  exact lt_of_lt_of_le hvol (measure_mono hsub)

lemma isOpen_openDomain : IsOpen (openDomain 1) :=
  (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))

lemma continuousOn_fSol_openDomain :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => fSol w.1 w.2.1 w.2.2) (openDomain 1) := by
  have hint : ContinuousOn
      (fun w : ℝ × ℝ × ℝ => ∫ ξ : ℝ in Ioi 0, igd (1 - w.1) w.2.2 ξ) (openDomain 1) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun ξ : ℝ => 6 * (ξ + 1) ^ (-(3 : ℝ) / 2))
      (fun w hw => (continuousOn_igd (1 - w.1) w.2.2).aestronglyMeasurable measurableSet_Ioi)
      (fun w hw => ?_) (integrableOn_const_mul_rpow 6) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      exact norm_igd_le hw.2.le hξ (1 - w.1)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      have hc : Continuous (fun w : ℝ × ℝ × ℝ => igd (1 - w.1) w.2.2 ξ) :=
        ((continuous_kern.comp ((continuous_const.sub continuous_fst).sub continuous_const)).mul
          continuous_const).mul
          (Real.continuous_exp.comp
            ((continuous_neg.comp (continuous_snd.comp continuous_snd)).mul continuous_const))
      exact hc.continuousOn
  refine hint.congr fun w hw => ?_
  have hτ : 0 < 1 - w.1 := sub_pos.mpr hw.1
  simp [fSol, uSol, hτ, hw.2]

lemma continuousOn_fSol_closedDomain :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => fSol w.1 w.2.1 w.2.2) (closedDomain 1) := by
  intro w₀ hw₀
  rcases lt_or_eq_of_le hw₀.1 with ht | ht
  · have hmem : w₀ ∈ openDomain 1 := ⟨ht, hw₀.2⟩
    exact ((continuousOn_fSol_openDomain.continuousAt
      (isOpen_openDomain.mem_nhds hmem))).continuousWithinAt
  · have hz : fSol w₀.1 w₀.2.1 w₀.2.2 = 0 := by simp [fSol, uSol, ht]
    rw [ContinuousWithinAt, hz]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun w : ℝ × ℝ × ℝ => 2 * (1 - w.1) ^ 3) ?_ ?_ ?_
    · have hc : Continuous (fun w : ℝ × ℝ × ℝ => 2 * (1 - w.1) ^ 3) :=
        continuous_const.mul ((continuous_const.sub continuous_fst).pow 3)
      have hval : 2 * (1 - w₀.1) ^ 3 = 0 := by simp [ht]
      simpa [hval] using (hc.tendsto w₀).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w _
      exact uSol_nonneg (1 - w.1) w.2.2
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact uSol_le_two_mul_cube (sub_nonneg.mpr hw.1) w.2.2

/-! ## Differentiation under the integral sign and joint continuity of partials -/

lemma hasDerivAt_uSol_tau {τ v : ℝ} (hτ : 0 < τ) (hv : 0 < v) :
    HasDerivAt (fun s : ℝ => uSol s v) (∫ ξ : ℝ in Ioi 0, igdTau τ v ξ) τ := by
  have hraw : HasDerivAt (fun s : ℝ => ∫ ξ : ℝ in Ioi 0, igd s v ξ)
      (∫ ξ : ℝ in Ioi 0, igdTau τ v ξ) τ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s ξ => igd s v ξ) (F' := fun s ξ => igdTau s v ξ)
      (bound := fun ξ : ℝ => 12 * (ξ + 1) ^ (-(3 : ℝ) / 2))
      (Ioi_mem_nhds hτ) ?_ (integrableOn_igd τ hv.le)
      ((continuousOn_igdTau τ v).aestronglyMeasurable measurableSet_Ioi) ?_
      (integrableOn_const_mul_rpow 12) ?_).2
    · exact Eventually.of_forall fun s =>
        (continuousOn_igd s v).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ s _
      exact norm_igdTau_le hv.le hξ s
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ _ s _
      have hd1 := HasDerivAt.comp s (hasDerivAt_kern (s - aFun ξ))
        ((hasDerivAt_id' s).sub_const (aFun ξ))
      have hd : HasDerivAt (fun r : ℝ => kern (r - aFun ξ)) (kern' (s - aFun ξ) * 1) s := hd1
      exact ((hd.mul_const (weight ξ)).mul_const (Real.exp (-v * ξ))).congr_deriv
        (by dsimp only [igdTau]; ring)
  have heq : (fun s : ℝ => uSol s v) =ᶠ[nhds τ] fun s : ℝ => ∫ ξ : ℝ in Ioi 0, igd s v ξ := by
    filter_upwards [Ioi_mem_nhds hτ] with s hs
    exact if_pos ⟨hs, hv⟩
  exact hraw.congr_of_eventuallyEq heq

lemma hasDerivAt_fSol_t {t v : ℝ} (ht : t < 1) (hv : 0 < v) (x : ℝ) :
    HasDerivAt (fun s : ℝ => fSol s x v) (-(∫ ξ : ℝ in Ioi 0, igdTau (1 - t) v ξ)) t := by
  have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
    ((hasDerivAt_id t).const_sub 1).congr_deriv (by ring)
  exact ((hasDerivAt_uSol_tau (sub_pos.mpr ht) hv).comp t hsub).congr_deriv (by ring)

lemma hasDerivAt_uSol_v {τ v : ℝ} (hτ : 0 < τ) (hv : 0 < v) :
    HasDerivAt (fun u : ℝ => uSol τ u) (∫ ξ : ℝ in Ioi 0, igdV τ v ξ) v := by
  have hc : 0 < v / 2 := half_pos hv
  have hmem : Ioi (v / 2) ∈ nhds v := Ioi_mem_nhds (half_lt_self hv)
  have hraw : HasDerivAt (fun u : ℝ => ∫ ξ : ℝ in Ioi 0, igd τ u ξ)
      (∫ ξ : ℝ in Ioi 0, igdV τ v ξ) v := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun ξ : ℝ => 6 * (ξ * Real.exp (-(v / 2) * ξ)))
      hmem ?_ (integrableOn_igd τ hv.le)
      ((continuousOn_igdV τ v).aestronglyMeasurable measurableSet_Ioi) ?_
      ((integrableOn_mul_exp_neg hc).const_mul 6) ?_).2
    · exact Eventually.of_forall fun u =>
        (continuousOn_igd τ u).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ u hu
      exact norm_igdV_le (le_of_lt hu) hξ τ
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ _ u _
      have hexp : HasDerivAt (fun r : ℝ => Real.exp (-r * ξ))
          ((-ξ) * Real.exp (-u * ξ)) u := by
        have hlin : HasDerivAt (fun r : ℝ => -r * ξ) (-ξ) u :=
          ((hasDerivAt_id' u).neg.mul_const ξ).congr_deriv (by ring)
        exact hlin.exp.congr_deriv (by ring)
      exact (hexp.const_mul (kern (τ - aFun ξ) * weight ξ)).congr_deriv
        (by simp only [igdV]; ring)
  have heq : (fun u : ℝ => uSol τ u) =ᶠ[nhds v] fun u : ℝ => ∫ ξ : ℝ in Ioi 0, igd τ u ξ := by
    filter_upwards [Ioi_mem_nhds hv] with u hu
    exact if_pos ⟨hτ, hu⟩
  exact hraw.congr_of_eventuallyEq heq

lemma hasDerivAt_uSolV_v {τ v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun u : ℝ => ∫ ξ : ℝ in Ioi 0, igdV τ u ξ)
      (∫ ξ : ℝ in Ioi 0, igdVV τ v ξ) v := by
  have hc : 0 < v / 2 := half_pos hv
  have hmem : Ioi (v / 2) ∈ nhds v := Ioi_mem_nhds (half_lt_self hv)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun ξ : ℝ => 6 * (ξ ^ 2 * Real.exp (-(v / 2) * ξ)))
    hmem ?_ (integrableOn_igdV τ hv)
    ((continuousOn_igdVV τ v).aestronglyMeasurable measurableSet_Ioi) ?_
    ((integrableOn_sq_mul_exp_neg hc).const_mul 6) ?_).2
  · exact Eventually.of_forall fun u =>
      (continuousOn_igdV τ u).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ u hu
    exact norm_igdVV_le (le_of_lt hu) hξ τ
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ _ u _
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (-r * ξ))
        ((-ξ) * Real.exp (-u * ξ)) u := by
      have hlin : HasDerivAt (fun r : ℝ => -r * ξ) (-ξ) u :=
        ((hasDerivAt_id' u).neg.mul_const ξ).congr_deriv (by ring)
      exact hlin.exp.congr_deriv (by ring)
    exact (hexp.const_mul (kern (τ - aFun ξ) * weight ξ * (-ξ))).congr_deriv
      (by simp only [igdVV]; ring)

lemma deriv_fSol_v {t v : ℝ} (ht : t < 1) (hv : 0 < v) (x : ℝ) :
    deriv (fun u : ℝ => fSol t x u) v = ∫ ξ : ℝ in Ioi 0, igdV (1 - t) v ξ :=
  (hasDerivAt_uSol_v (sub_pos.mpr ht) hv).deriv

lemma deriv_deriv_fSol_v {t v : ℝ} (ht : t < 1) (hv : 0 < v) (x : ℝ) :
    deriv (fun u : ℝ => deriv (fun u' : ℝ => fSol t x u') u) v =
      ∫ ξ : ℝ in Ioi 0, igdVV (1 - t) v ξ := by
  have heq : (fun u : ℝ => deriv (fun u' : ℝ => fSol t x u') u) =ᶠ[nhds v]
      fun u : ℝ => ∫ ξ : ℝ in Ioi 0, igdV (1 - t) u ξ := by
    filter_upwards [Ioi_mem_nhds hv] with u hu
    exact deriv_fSol_v ht hu x
  exact ((hasDerivAt_uSolV_v (τ := 1 - t) hv).congr_of_eventuallyEq heq).deriv

lemma continuousOn_deriv_t :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => deriv (fun s => fSol s w.2.1 w.2.2) w.1) (openDomain 1) := by
  have hint : ContinuousOn
      (fun w : ℝ × ℝ × ℝ => -(∫ ξ : ℝ in Ioi 0, igdTau (1 - w.1) w.2.2 ξ)) (openDomain 1) := by
    refine ContinuousOn.neg ?_
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun ξ : ℝ => 12 * (ξ + 1) ^ (-(3 : ℝ) / 2))
      (fun w _ => (continuousOn_igdTau (1 - w.1) w.2.2).aestronglyMeasurable measurableSet_Ioi)
      (fun w hw => ?_) (integrableOn_const_mul_rpow 12) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      exact norm_igdTau_le hw.2.le hξ (1 - w.1)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ _
      have hc : Continuous (fun w : ℝ × ℝ × ℝ => igdTau (1 - w.1) w.2.2 ξ) :=
        ((continuous_kern'.comp ((continuous_const.sub continuous_fst).sub continuous_const)).mul
          continuous_const).mul
          (Real.continuous_exp.comp
            ((continuous_neg.comp (continuous_snd.comp continuous_snd)).mul continuous_const))
      exact hc.continuousOn
  exact hint.congr fun w hw => (hasDerivAt_fSol_t hw.1 hw.2 w.2.1).deriv

lemma continuousOn_deriv_v :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => deriv (fun u => fSol w.1 w.2.1 u) w.2.2) (openDomain 1) := by
  intro w₀ hw₀
  have hc : 0 < w₀.2.2 / 2 := half_pos hw₀.2
  let U : Set (ℝ × ℝ × ℝ) := {w | w.1 < 1 ∧ w₀.2.2 / 2 < w.2.2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
  have hw₀U : w₀ ∈ U := ⟨hw₀.1, half_lt_self hw₀.2⟩
  have hint : ContinuousOn
      (fun w : ℝ × ℝ × ℝ => ∫ ξ : ℝ in Ioi 0, igdV (1 - w.1) w.2.2 ξ) U := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun ξ : ℝ => 6 * (ξ * Real.exp (-(w₀.2.2 / 2) * ξ)))
      (fun w _ => (continuousOn_igdV (1 - w.1) w.2.2).aestronglyMeasurable measurableSet_Ioi)
      (fun w hw => ?_) ((integrableOn_mul_exp_neg hc).const_mul 6) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      exact norm_igdV_le hw.2.le hξ (1 - w.1)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ _
      have hcf : Continuous (fun w : ℝ × ℝ × ℝ => igdV (1 - w.1) w.2.2 ξ) :=
        (((continuous_kern.comp ((continuous_const.sub continuous_fst).sub continuous_const)).mul
          continuous_const).mul continuous_const).mul
          (Real.continuous_exp.comp
            ((continuous_neg.comp (continuous_snd.comp continuous_snd)).mul continuous_const))
      exact hcf.continuousOn
  have hcongr : ContinuousOn
      (fun w : ℝ × ℝ × ℝ => deriv (fun u => fSol w.1 w.2.1 u) w.2.2) U :=
    hint.congr fun w hw => deriv_fSol_v hw.1 (lt_trans hc hw.2) w.2.1
  exact (hcongr.continuousAt (hU_open.mem_nhds hw₀U)).continuousWithinAt

lemma continuousOn_deriv_vv :
    ContinuousOn (fun w : ℝ × ℝ × ℝ =>
      deriv (fun u => deriv (fun u' => fSol w.1 w.2.1 u') u) w.2.2) (openDomain 1) := by
  intro w₀ hw₀
  have hc : 0 < w₀.2.2 / 2 := half_pos hw₀.2
  let U : Set (ℝ × ℝ × ℝ) := {w | w.1 < 1 ∧ w₀.2.2 / 2 < w.2.2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
  have hw₀U : w₀ ∈ U := ⟨hw₀.1, half_lt_self hw₀.2⟩
  have hint : ContinuousOn
      (fun w : ℝ × ℝ × ℝ => ∫ ξ : ℝ in Ioi 0, igdVV (1 - w.1) w.2.2 ξ) U := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun ξ : ℝ => 6 * (ξ ^ 2 * Real.exp (-(w₀.2.2 / 2) * ξ)))
      (fun w _ => (continuousOn_igdVV (1 - w.1) w.2.2).aestronglyMeasurable measurableSet_Ioi)
      (fun w hw => ?_) ((integrableOn_sq_mul_exp_neg hc).const_mul 6) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      exact norm_igdVV_le hw.2.le hξ (1 - w.1)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ _
      have hcf : Continuous (fun w : ℝ × ℝ × ℝ => igdVV (1 - w.1) w.2.2 ξ) :=
        (((continuous_kern.comp ((continuous_const.sub continuous_fst).sub continuous_const)).mul
          continuous_const).mul continuous_const).mul
          (Real.continuous_exp.comp
            ((continuous_neg.comp (continuous_snd.comp continuous_snd)).mul continuous_const))
      exact hcf.continuousOn
  have hcongr : ContinuousOn
      (fun w : ℝ × ℝ × ℝ =>
        deriv (fun u => deriv (fun u' => fSol w.1 w.2.1 u') u) w.2.2) U :=
    hint.congr fun w hw => deriv_deriv_fSol_v hw.1 (lt_trans hc hw.2) w.2.1
  exact (hcongr.continuousAt (hU_open.mem_nhds hw₀U)).continuousWithinAt

lemma contDiffOn_fSol_spatial {t : ℝ} (ht : t < 1) :
    ContDiffOn ℝ 2 (fun z : ℝ × ℝ => fSol t z.1 z.2) spatialDomain := by
  have hτ : 0 < 1 - t := sub_pos.mpr ht
  let g : ℝ → ℝ := fun v => uSol (1 - t) v
  let g1 : ℝ → ℝ := fun v => ∫ ξ : ℝ in Ioi 0, igdV (1 - t) v ξ
  let g2 : ℝ → ℝ := fun v => ∫ ξ : ℝ in Ioi 0, igdVV (1 - t) v ξ
  have hg2_cont : ContinuousOn g2 (Ioi 0) := by
    let emb : ℝ → ℝ × ℝ × ℝ := fun v => (t, 0, v)
    have hemb : Continuous emb :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hcomp : ContinuousOn
        (fun v : ℝ => deriv (fun u => deriv (fun u' => fSol t 0 u') u) v) (Ioi 0) :=
      continuousOn_deriv_vv.comp hemb.continuousOn (fun _ hv => ⟨ht, hv⟩)
    exact hcomp.congr fun v hv => (deriv_deriv_fSol_v ht hv 0).symm
  have hg1_diff : DifferentiableOn ℝ g1 (Ioi 0) := fun v hv =>
    (hasDerivAt_uSolV_v (τ := 1 - t) hv).differentiableAt.differentiableWithinAt
  have hg1_c1 : ContDiffOn ℝ 1 g1 (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨hg1_diff, by simp, contDiffOn_zero.mpr ?_⟩
    exact hg2_cont.congr fun v hv => (hasDerivAt_uSolV_v (τ := 1 - t) hv).deriv
  have hg_diff : DifferentiableOn ℝ g (Ioi 0) := fun v hv =>
    (hasDerivAt_uSol_v hτ hv).differentiableAt.differentiableWithinAt
  have hg_c2 : ContDiffOn ℝ 2 g (Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨hg_diff, by simp, ?_⟩
    exact hg1_c1.congr fun v hv => (hasDerivAt_uSol_v hτ hv).deriv
  exact hg_c2.comp contDiff_snd.contDiffOn fun _ hz => hz

/-! ## Evaluation of the non-local SVJJ jump integral -/

noncomputable def stdNorm (m zx : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(zx - m) ^ 2 / 2)

lemma stdNorm_pos (m zx : ℝ) : 0 < stdNorm m zx :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos))) (Real.exp_pos _)

lemma integrable_stdNorm (m : ℝ) : Integrable (stdNorm m) volume := by
  have h0 : Integrable (fun y : ℝ => Real.exp (-(1 / 2 : ℝ) * y ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have h1 : Integrable (fun zx : ℝ => Real.exp (-(zx - m) ^ 2 / 2)) volume := by
    convert h0.comp_sub_right m using 1
    ext zx
    congr 1
    ring
  exact h1.const_mul (Real.sqrt (2 * Real.pi))⁻¹

lemma integral_stdNorm (m : ℝ) : ∫ zx : ℝ, stdNorm m zx = 1 := by
  unfold stdNorm
  rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ => Real.exp (-y ^ 2 / 2)) m]
  have hrew : (fun y : ℝ => Real.exp (-y ^ 2 / 2)) =
      fun y : ℝ => Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
    ext y; congr 1; ring
  rw [hrew, integral_gaussian (1 / 2 : ℝ)]
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  have hpos : (0 : ℝ) < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
  rw [hdiv, inv_mul_cancel₀ hpos.ne']

lemma jumpDensity_cex (zx zv : ℝ) :
    jumpDensity cexParams zx zv = stdNorm (1 / 2 + 1 / 4 * zv) zx * Real.exp (-zv) := by
  unfold jumpDensity cexParams stdNorm
  simp only [mul_one, one_pow, div_one, one_div]
  have harg : -((zx - 2⁻¹ - 4⁻¹ * zv) ^ 2 / 2) - zv =
      -(zx - (2⁻¹ + 4⁻¹ * zv)) ^ 2 / 2 + -zv := by ring
  rw [harg, Real.exp_add]
  ring

lemma jump_integrableOn {t v : ℝ} (ht : t < 1) (hv : 0 < v) (x : ℝ) :
    IntegrableOn (fun z : ℝ × ℝ =>
      (fSol t (x + z.1) (v + z.2) - fSol t x v) * jumpDensity cexParams z.1 z.2)
      (univ ×ˢ Ioi (0 : ℝ)) volume := by
  let μv : Measure ℝ := volume.restrict (Ioi 0)
  have hmeas_eq : (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioi (0 : ℝ)) =
      (volume : Measure ℝ).prod μv := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [IntegrableOn, hmeas_eq]
  let φ : ℝ → ℝ := fun zv => (uSol (1 - t) (v + zv) - uSol (1 - t) v) * Real.exp (-zv)
  let F : ℝ × ℝ → ℝ := fun z => φ z.2 * stdNorm (1 / 2 + 1 / 4 * z.2) z.1
  have hF_eq : (fun z : ℝ × ℝ =>
      (fSol t (x + z.1) (v + z.2) - fSol t x v) * jumpDensity cexParams z.1 z.2) = F := by
    ext z
    simp only [F, φ, fSol, jumpDensity_cex]
    ring
  rw [hF_eq, ← integrable_swap_iff]
  have hcont_u : ContinuousOn (fun zv : ℝ => uSol (1 - t) (v + zv)) (Ioi 0) := by
    let emb : ℝ → ℝ × ℝ × ℝ := fun zv => (t, 0, v + zv)
    have hemb : Continuous emb :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_const.add continuous_id))
    exact continuousOn_fSol_openDomain.comp hemb.continuousOn (fun _ hzv => ⟨ht, add_pos hv hzv⟩)
  have hcont_swap : ContinuousOn (F ∘ Prod.swap) (Ioi 0 ×ˢ univ) := by
    have hφc : ContinuousOn (fun p : ℝ × ℝ => φ p.1) (Ioi 0 ×ˢ univ) :=
      ((hcont_u.sub continuousOn_const).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn).comp
        continuous_fst.continuousOn (fun _ hp => hp.1)
    have hnc : Continuous (fun p : ℝ × ℝ => stdNorm (1 / 2 + 1 / 4 * p.1) p.2) :=
      continuous_const.mul (Real.continuous_exp.comp
        (((continuous_neg.comp
          ((continuous_snd.sub (continuous_const.add
            (continuous_const.mul continuous_fst))).pow 2))).div_const 2))
    exact hφc.mul hnc.continuousOn
  have haesm : AEStronglyMeasurable (F ∘ Prod.swap) (μv.prod volume) := by
    have hprod : μv.prod (volume : Measure ℝ) =
        (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ univ) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod]
    exact hcont_swap.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  rw [integrable_prod_iff haesm]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with zv _
    exact (integrable_stdNorm (1 / 2 + 1 / 4 * zv)).const_mul (φ zv)
  · have hdom : Integrable (fun zv : ℝ => 24 * Real.exp (-1 * zv)) μv :=
      (integrableOn_exp_neg_mul zero_lt_one).const_mul 24
    have hnorm_eq : (fun zv : ℝ => ∫ zx : ℝ, ‖(F ∘ Prod.swap) (zv, zx)‖) =
        fun zv : ℝ => |φ zv| := by
      ext zv
      simp only [Function.comp_apply, Prod.swap_prod_mk, F, Real.norm_eq_abs, abs_mul]
      have hpos : (fun zx : ℝ => |φ zv| * |stdNorm (1 / 2 + 1 / 4 * zv) zx|) =
          fun zx : ℝ => |φ zv| * stdNorm (1 / 2 + 1 / 4 * zv) zx := by
        ext zx; rw [abs_of_pos (stdNorm_pos _ _)]
      rw [hpos, integral_const_mul, integral_stdNorm, mul_one]
    rw [hnorm_eq]
    have hφ_cont : ContinuousOn (fun zv : ℝ => |φ zv|) (Ioi 0) :=
      continuous_abs.comp_continuousOn
        ((hcont_u.sub continuousOn_const).mul
          (Real.continuous_exp.comp continuous_neg).continuousOn)
    refine hdom.mono' (hφ_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with zv _
    rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_one_mul]
    have hu1 := uSol_nonneg (1 - t) (v + zv)
    have hu2 := uSol_le_twelve (1 - t) (v + zv)
    have hu3 := uSol_nonneg (1 - t) v
    have hu4 := uSol_le_twelve (1 - t) v
    have hdiff : |uSol (1 - t) (v + zv) - uSol (1 - t) v| ≤ 24 := by
      rw [abs_le]; constructor <;> linarith
    exact mul_le_mul_of_nonneg_right hdiff (Real.exp_nonneg _)

lemma integrableOn_igd_mul_inv (τ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    IntegrableOn (fun ξ : ℝ => igd τ v ξ * (ξ + 1)⁻¹) (Ioi 0) volume := by
  have hne : ∀ ξ ∈ Ioi (0 : ℝ), ξ + 1 ≠ 0 := fun ξ hξ =>
    ne_of_gt (add_pos (show (0 : ℝ) < ξ from hξ) zero_lt_one)
  have hcont : ContinuousOn (fun ξ : ℝ => igd τ v ξ * (ξ + 1)⁻¹) (Ioi 0) :=
    (continuousOn_igd τ v).mul ((continuousOn_id.add continuousOn_const).inv₀ hne)
  refine (integrableOn_const_mul_rpow 6).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  have hξ' : (0 : ℝ) < ξ := hξ
  have h1p : (0 : ℝ) < ξ + 1 := add_pos hξ' zero_lt_one
  have hinv : (ξ + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr h1p)]
  exact le_trans (mul_le_mul_of_nonneg_left hinv (abs_nonneg _))
    (by simpa [Real.norm_eq_abs] using norm_igd_le hv hξ' τ)

lemma jump_integral_eq {t v : ℝ} (ht : t < 1) (hv : 0 < v) (x : ℝ) :
    ∫ z : ℝ × ℝ in univ ×ˢ Ioi (0 : ℝ),
      (fSol t (x + z.1) (v + z.2) - fSol t x v) * jumpDensity cexParams z.1 z.2 =
    ∫ ξ : ℝ in Ioi 0, igd (1 - t) v ξ * ((ξ + 1)⁻¹ - 1) := by
  have hτ : 0 < 1 - t := sub_pos.mpr ht
  let τ : ℝ := 1 - t
  have hint := jump_integrableOn ht hv x
  have hmeas_eq : (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioi (0 : ℝ)) =
      (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hint' : Integrable (fun z : ℝ × ℝ =>
      (fSol t (x + z.1) (v + z.2) - fSol t x v) * jumpDensity cexParams z.1 z.2)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    simpa only [IntegrableOn, hmeas_eq] using hint
  rw [hmeas_eq, integral_prod_symm _ hint']
  have hstep1 : ∫ zv : ℝ in Ioi 0,
      (∫ zx : ℝ,
        (fSol t (x + zx) (v + zv) - fSol t x v) * jumpDensity cexParams zx zv) =
      ∫ zv : ℝ in Ioi 0, (uSol τ (v + zv) - uSol τ v) * Real.exp (-zv) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun zv _ => ?_
    have hrew : (fun zx : ℝ =>
        (fSol t (x + zx) (v + zv) - fSol t x v) * jumpDensity cexParams zx zv) =
        fun zx : ℝ =>
          ((uSol τ (v + zv) - uSol τ v) * Real.exp (-zv)) *
            stdNorm (1 / 2 + 1 / 4 * zv) zx := by
      ext zx; simp only [fSol, τ, jumpDensity_cex]; ring
    rw [hrew, integral_const_mul, integral_stdNorm, mul_one]
  rw [hstep1]
  have hcont_u : ContinuousOn (fun zv : ℝ => uSol τ (v + zv)) (Ioi 0) := by
    let emb : ℝ → ℝ × ℝ × ℝ := fun zv => (t, 0, v + zv)
    have hemb : Continuous emb :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_const.add continuous_id))
    exact continuousOn_fSol_openDomain.comp hemb.continuousOn (fun _ hzv => ⟨ht, add_pos hv hzv⟩)
  have hexp1 : IntegrableOn (fun zv : ℝ => Real.exp (-zv)) (Ioi 0) volume := by
    simpa using integrableOn_exp_neg_mul zero_lt_one
  have hint_pos : IntegrableOn (fun zv : ℝ => uSol τ (v + zv) * Real.exp (-zv)) (Ioi 0) volume := by
    refine (hexp1.const_mul 12).mono'
      ((hcont_u.mul (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with zv _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (uSol_nonneg _ _) (Real.exp_nonneg _))]
    exact mul_le_mul_of_nonneg_right (uSol_le_twelve _ _) (Real.exp_nonneg _)
  have hint_cst : IntegrableOn (fun zv : ℝ => uSol τ v * Real.exp (-zv)) (Ioi 0) volume :=
    hexp1.const_mul (uSol τ v)
  have hsub_eq : (fun zv : ℝ => (uSol τ (v + zv) - uSol τ v) * Real.exp (-zv)) =
      fun zv : ℝ => uSol τ (v + zv) * Real.exp (-zv) - uSol τ v * Real.exp (-zv) := by
    ext zv; ring
  rw [hsub_eq, integral_sub hint_pos hint_cst, integral_const_mul]
  have hint_e1 : ∫ zv : ℝ in Ioi 0, Real.exp (-zv) = 1 := by
    simpa using integral_exp_neg_mul zero_lt_one
  rw [hint_e1, mul_one]
  -- Fubini on `(0, ∞) × (0, ∞)` for `∫ zv, uSol τ (v + zv) * exp (-zv)`.
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℝ → ℝ → ℝ := fun zv ξ => igd τ v ξ * Real.exp (-(ξ + 1) * zv)
  have hshift : ∫ zv : ℝ in Ioi 0, uSol τ (v + zv) * Real.exp (-zv) =
      ∫ zv : ℝ, (∫ ξ : ℝ, K zv ξ ∂μ) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun zv hzv => ?_
    have hvp : 0 < v + zv := add_pos hv hzv
    rw [uSol, if_pos ⟨hτ, hvp⟩, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
    simp only [K, igd, mul_assoc]
    congr 2
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    have hdom : Integrable
        (fun p : ℝ × ℝ => Real.exp (-p.1) * (6 * (p.2 + 1) ^ (-(3 : ℝ) / 2))) (μ.prod μ) :=
      hexp1.mul_prod (integrableOn_const_mul_rpow 6)
    have hKc : ContinuousOn (Function.uncurry K) (Ioi 0 ×ˢ Ioi 0) :=
      ((continuousOn_igd τ v).comp continuous_snd.continuousOn (fun _ hp => hp.2)).mul
        (Real.continuous_exp.comp
          ((continuous_neg.comp (continuous_snd.add continuous_const)).mul
            continuous_fst)).continuousOn
    have haesm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
      rw [Measure.prod_restrict]
      exact hKc.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
    refine hdom.mono' haesm ?_
    have hmem : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    filter_upwards [hmem] with p hp
    have hzv : 0 < p.1 := hp.1
    have hξ : 0 < p.2 := hp.2
    simp only [Function.uncurry, K, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |igd τ v p.2| ≤ 6 * (p.2 + 1) ^ (-(3 : ℝ) / 2) := by
      simpa [Real.norm_eq_abs] using norm_igd_le hv.le hξ τ
    have h2 : Real.exp (-(p.2 + 1) * p.1) ≤ Real.exp (-p.1) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      |igd τ v p.2| * Real.exp (-(p.2 + 1) * p.1)
        ≤ 6 * (p.2 + 1) ^ (-(3 : ℝ) / 2) * Real.exp (-p.1) :=
          mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)
      _ = Real.exp (-p.1) * (6 * (p.2 + 1) ^ (-(3 : ℝ) / 2)) := mul_comm _ _
  have hswap : ∫ zv : ℝ, (∫ ξ : ℝ, K zv ξ ∂μ) ∂μ =
      ∫ ξ : ℝ in Ioi 0, igd τ v ξ * (ξ + 1)⁻¹ := by
    rw [integral_integral_swap hK_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
    have h1 : 0 < ξ + 1 := by linarith [show (0 : ℝ) < ξ from hξ]
    simp only [K]
    rw [integral_const_mul, integral_exp_neg_mul h1]
  rw [hshift, hswap, uSol, if_pos ⟨hτ, hv⟩,
    ← integral_sub (integrableOn_igd_mul_inv τ hv.le) (integrableOn_igd τ hv.le)]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
  ring

/-! ## Integration by parts and verification of `ℬ^Q fSol = r fSol` -/

lemma setIntegral_Ioi_eq_of_cutoff {c : ℝ} (hc : 0 < c) {h : ℝ → ℝ}
    (hint : IntegrableOn h (Ioi 0) volume) (hzero : ∀ ξ : ℝ, 0 < ξ → ξ ≤ c → h ξ = 0) :
    ∫ ξ : ℝ in Ioi 0, h ξ = ∫ ξ : ℝ in Ioi c, h ξ := by
  have hunion : Ioi (0 : ℝ) = Ioc 0 c ∪ Ioi c := (Ioc_union_Ioi_eq_Ioi hc.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) c) (Ioi c) :=
    disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hc.le))]
  have hz : ∫ ξ : ℝ in Ioc 0 c, h ξ = 0 := by
    have : ∫ ξ : ℝ in Ioc 0 c, h ξ = ∫ _ : ℝ in Ioc 0 c, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc fun ξ hξ => hzero ξ hξ.1 hξ.2
    simpa using this
  rw [hz, zero_add]

lemma ibp_identity {τ v : ℝ} (hτ : 0 < τ) (hv : 0 < v) :
    v * (∫ ξ : ℝ in Ioi 0, (igdVV τ v ξ - igdV τ v ξ)) =
      ∫ ξ : ℝ in Ioi 0,
        (igdTau τ v ξ + igd τ v ξ * ((1 / 2) * ξ + 2 - (ξ + 1)⁻¹)) := by
  have hexp1 : 0 < Real.exp τ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hτ)
  let c : ℝ := (2 * (Real.exp τ - 1))⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  let G : ℝ → ℝ := fun ξ => kern (τ - aFun ξ) * ((ξ ^ 2 + ξ) * weight ξ)
  let G' : ℝ → ℝ := fun ξ =>
    kern' (τ - aFun ξ) * weight ξ +
      kern (τ - aFun ξ) * weight ξ * ((1 / 2) * ξ + 2 - (ξ + 1)⁻¹)
  let H : ℝ → ℝ := fun ξ => G ξ * Real.exp (-v * ξ)
  let H' : ℝ → ℝ := fun ξ => G' ξ * Real.exp (-v * ξ) - v * (igdVV τ v ξ - igdV τ v ξ)
  have hH_deriv : ∀ ξ : ℝ, 0 < ξ → HasDerivAt H (H' ξ) ξ := by
    intro ξ hξ
    have hqp : 0 < ξ ^ 2 + ξ := by positivity
    have hdk : HasDerivAt (fun s : ℝ => kern (τ - aFun s))
        (kern' (τ - aFun ξ) * (ξ ^ 2 + ξ)⁻¹) ξ := by
      have hsub : HasDerivAt (fun s : ℝ => τ - aFun s) ((ξ ^ 2 + ξ)⁻¹) ξ := by
        simpa using (hasDerivAt_aFun hξ).const_sub τ
      exact (hasDerivAt_kern (τ - aFun ξ)).comp ξ hsub
    have hdG : HasDerivAt G (G' ξ) ξ :=
      (hdk.mul (hasDerivAt_quad_mul_weight hξ)).congr_deriv
        (by dsimp only [G']; field_simp [hqp.ne'])
    have hde : HasDerivAt (fun s : ℝ => Real.exp (-v * s)) (-v * Real.exp (-v * ξ)) ξ := by
      have hlin : HasDerivAt (fun s : ℝ => -v * s) (-v) ξ :=
        ((hasDerivAt_id' ξ).const_mul (-v)).congr_deriv (by ring)
      exact hlin.exp.congr_deriv (by ring)
    exact (hdG.mul hde).congr_deriv (by dsimp only [H', G, igdVV, igdV]; ring)
  have hH_cont : ContinuousWithinAt H (Ici c) c :=
    (hH_deriv c hc).continuousAt.continuousWithinAt
  have hHc : H c = 0 := by
    have hnp : τ - aFun c ≤ 0 := tau_sub_aFun_nonpos hτ hc le_rfl
    simp [H, G, kern_of_nonpos hnp]
  have hH_tend : Tendsto H atTop (nhds 0) := by
    have hdom : Tendsto (fun ξ : ℝ =>
        6 * (ξ ^ 2 * Real.exp (-v * ξ) + ξ * Real.exp (-v * ξ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun ξ : ℝ => 8 / v ^ 2 * Real.exp (-(v / 2) * ξ)) atTop (nhds 0) := by
        simpa using (tendsto_exp_neg_mul_atTop (half_pos hv)).const_mul (8 / v ^ 2)
      have h2 : Tendsto (fun ξ : ℝ => 2 / v * Real.exp (-(v / 2) * ξ)) atTop (nhds 0) := by
        simpa using (tendsto_exp_neg_mul_atTop (half_pos hv)).const_mul (2 / v)
      have hs1 : Tendsto (fun ξ : ℝ => ξ ^ 2 * Real.exp (-v * ξ)) atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
          (Eventually.of_forall fun ξ => mul_nonneg (sq_nonneg ξ) (Real.exp_nonneg _))
          ((eventually_ge_atTop 0).mono fun ξ hξ => sq_mul_exp_neg_le hv hξ)
      have hs2 : Tendsto (fun ξ : ℝ => ξ * Real.exp (-v * ξ)) atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
          ((eventually_ge_atTop 0).mono fun ξ hξ => mul_nonneg hξ (Real.exp_nonneg _))
          ((eventually_ge_atTop 0).mono fun _ _ => mul_exp_neg_le hv)
      simpa using (hs1.add hs2).const_mul 6
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      ((eventually_gt_atTop 0).mono fun ξ hξ => ?_)
      ((eventually_gt_atTop 0).mono fun ξ hξ => ?_)
    · exact mul_nonneg (mul_nonneg (kern_nonneg _)
        (mul_nonneg (by positivity) (weight_pos hξ).le)) (Real.exp_nonneg _)
    · have hkw : kern (τ - aFun ξ) * weight ξ ≤ 6 := by
        simpa using mul_le_mul (kern_le_six _) (weight_le_one hξ) (weight_pos hξ).le (by norm_num)
      have hrew : H ξ = (kern (τ - aFun ξ) * weight ξ) *
          (ξ ^ 2 * Real.exp (-v * ξ) + ξ * Real.exp (-v * ξ)) := by
        simp only [H, G]; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hkw (by positivity)
  have hint_lhs : IntegrableOn (fun ξ : ℝ => igdVV τ v ξ - igdV τ v ξ) (Ioi 0) volume :=
    (integrableOn_igdVV τ hv).sub (integrableOn_igdV τ hv)
  have hint_mid : IntegrableOn
      (fun ξ : ℝ => igd τ v ξ * ((1 / 2) * ξ + 2 - (ξ + 1)⁻¹)) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun ξ : ℝ => -(1 / 2 : ℝ) * igdV τ v ξ) (Ioi 0) volume :=
      (integrableOn_igdV τ hv).const_mul (-(1 / 2 : ℝ))
    have h2 : IntegrableOn (fun ξ : ℝ => 2 * igd τ v ξ) (Ioi 0) volume :=
      (integrableOn_igd τ hv.le).const_mul 2
    have h3 : IntegrableOn (fun ξ : ℝ => igd τ v ξ * (ξ + 1)⁻¹) (Ioi 0) volume :=
      integrableOn_igd_mul_inv τ hv.le
    exact ((h1.add h2).sub h3).congr_fun
      (fun ξ _ => by simp only [Pi.add_apply, Pi.sub_apply, igd, igdV]; ring) measurableSet_Ioi
  have hint_rhs : IntegrableOn
      (fun ξ : ℝ => igdTau τ v ξ + igd τ v ξ * ((1 / 2) * ξ + 2 - (ξ + 1)⁻¹))
      (Ioi 0) volume :=
    (integrableOn_igdTau τ hv.le).add hint_mid
  have hint_H' : IntegrableOn H' (Ioi c) volume := by
    have h0 : IntegrableOn H' (Ioi 0) volume :=
      (hint_rhs.sub (hint_lhs.const_mul v)).congr_fun
        (fun ξ _ => by simp only [Pi.sub_apply, H', G', igdTau, igd]; ring) measurableSet_Ioi
    exact h0.mono_set (Ioi_subset_Ioi hc.le)
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto hH_cont
    (fun ξ hξ => hH_deriv ξ (lt_trans hc hξ)) hint_H' hH_tend
  rw [hHc, sub_zero] at hibp
  have hibp2 : (∫ ξ : ℝ in Ioi c,
        (igdTau τ v ξ + igd τ v ξ * ((1 / 2) * ξ + 2 - (ξ + 1)⁻¹))) -
      v * (∫ ξ : ℝ in Ioi c, (igdVV τ v ξ - igdV τ v ξ)) = 0 := by
    have hr_c : IntegrableOn
        (fun ξ : ℝ => igdTau τ v ξ + igd τ v ξ * ((1 / 2) * ξ + 2 - (ξ + 1)⁻¹))
        (Ioi c) volume := hint_rhs.mono_set (Ioi_subset_Ioi hc.le)
    have hl_c : IntegrableOn
        (fun ξ : ℝ => v * (igdVV τ v ξ - igdV τ v ξ)) (Ioi c) volume :=
      (hint_lhs.mono_set (Ioi_subset_Ioi hc.le)).const_mul v
    rw [← integral_const_mul, ← integral_sub hr_c hl_c]
    have hcongr : ∫ ξ : ℝ in Ioi c,
        ((igdTau τ v ξ + igd τ v ξ * ((1 / 2) * ξ + 2 - (ξ + 1)⁻¹)) -
          v * (igdVV τ v ξ - igdV τ v ξ)) = ∫ ξ : ℝ in Ioi c, H' ξ :=
      setIntegral_congr_fun measurableSet_Ioi fun ξ _ => by
        dsimp only [H', G', igdTau, igd]; ring
    rw [hcongr, hibp]
  have hcut1 : ∫ ξ : ℝ in Ioi 0, (igdVV τ v ξ - igdV τ v ξ) =
      ∫ ξ : ℝ in Ioi c, (igdVV τ v ξ - igdV τ v ξ) := by
    refine setIntegral_Ioi_eq_of_cutoff hc hint_lhs fun ξ hξ hle => ?_
    have hnp := tau_sub_aFun_nonpos hτ hξ hle
    simp [igdVV, igdV, kern_of_nonpos hnp]
  have hcut2 : ∫ ξ : ℝ in Ioi 0,
        (igdTau τ v ξ + igd τ v ξ * ((1 / 2) * ξ + 2 - (ξ + 1)⁻¹)) =
      ∫ ξ : ℝ in Ioi c,
        (igdTau τ v ξ + igd τ v ξ * ((1 / 2) * ξ + 2 - (ξ + 1)⁻¹)) := by
    refine setIntegral_Ioi_eq_of_cutoff hc hint_rhs fun ξ hξ hle => ?_
    have hnp := tau_sub_aFun_nonpos hτ hξ hle
    simp [igdTau, igd, kern_of_nonpos hnp, kern'_of_nonpos hnp]
  rw [hcut1, hcut2]
  linarith

lemma fSol_pide {t v : ℝ} (ht : t < 1) (hv : 0 < v) (x : ℝ) :
    opBQ cexParams fSol t x v = cexParams.r * fSol t x v := by
  have hτ : 0 < 1 - t := sub_pos.mpr ht
  let τ : ℝ := 1 - t
  have hdt : deriv (fun s => fSol s x v) t = -(∫ ξ : ℝ in Ioi 0, igdTau τ v ξ) :=
    (hasDerivAt_fSol_t ht hv x).deriv
  have hdx : deriv (fun y => fSol t y v) x = 0 := deriv_const x (uSol τ v)
  have hdxv : deriv (fun y => deriv (fun w => fSol t y w) v) x = 0 :=
    deriv_const x (deriv (fun w => uSol τ w) v)
  have hdxx : deriv (fun y => deriv (fun y' => fSol t y' v) y) x = 0 := by
    simp [fSol]
  have hdv : deriv (fun w => fSol t x w) v = ∫ ξ : ℝ in Ioi 0, igdV τ v ξ :=
    deriv_fSol_v ht hv x
  have hdvv : deriv (fun w => deriv (fun w' => fSol t x w') w) v =
      ∫ ξ : ℝ in Ioi 0, igdVV τ v ξ :=
    deriv_deriv_fSol_v ht hv x
  have hjump := jump_integral_eq ht hv x
  have hsq2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  unfold opBQ
  rw [hdt, hdx, hdv, hdxv, hdxx, hdvv, hjump]
  simp only [cexParams, hsq2, fSol, one_mul, mul_zero, add_zero]
  change -(∫ ξ : ℝ in Ioi 0, igdTau τ v ξ) +
      (1 / 2 - v) * (∫ ξ : ℝ in Ioi 0, igdV τ v ξ) +
      1 / 2 * 2 * v * (∫ ξ : ℝ in Ioi 0, igdVV τ v ξ) +
      (∫ ξ : ℝ in Ioi 0, igd τ v ξ * ((ξ + 1)⁻¹ - 1)) = uSol τ v
  have hfu : uSol τ v = ∫ ξ : ℝ in Ioi 0, igd τ v ξ := if_pos ⟨hτ, hv⟩
  rw [hfu]
  have hv_diff : v * (∫ ξ : ℝ in Ioi 0, igdVV τ v ξ) - v * (∫ ξ : ℝ in Ioi 0, igdV τ v ξ) =
      v * (∫ ξ : ℝ in Ioi 0, (igdVV τ v ξ - igdV τ v ξ)) := by
    rw [integral_sub (integrableOn_igdVV τ hv) (integrableOn_igdV τ hv), mul_sub]
  have hibp := ibp_identity hτ hv
  have hint_jump : IntegrableOn (fun ξ : ℝ => igd τ v ξ * ((ξ + 1)⁻¹ - 1)) (Ioi 0) volume :=
    ((integrableOn_igd_mul_inv τ hv.le).sub (integrableOn_igd τ hv.le)).congr_fun
      (fun ξ _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hint_mid : IntegrableOn
      (fun ξ : ℝ => igd τ v ξ * ((1 / 2) * ξ + 2 - (ξ + 1)⁻¹)) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun ξ : ℝ => -(1 / 2 : ℝ) * igdV τ v ξ) (Ioi 0) volume :=
      (integrableOn_igdV τ hv).const_mul (-(1 / 2 : ℝ))
    have h2 : IntegrableOn (fun ξ : ℝ => igd τ v ξ) (Ioi 0) volume :=
      integrableOn_igd τ hv.le
    exact ((h1.add h2).sub hint_jump).congr_fun
      (fun ξ _ => by simp only [Pi.add_apply, Pi.sub_apply, igd, igdV]; ring) measurableSet_Ioi
  rw [integral_add (integrableOn_igdTau τ hv.le) hint_mid] at hibp
  have hcancel : (∫ ξ : ℝ in Ioi 0, igd τ v ξ * ((1 / 2) * ξ + 2 - (ξ + 1)⁻¹)) +
      (1 / 2 : ℝ) * (∫ ξ : ℝ in Ioi 0, igdV τ v ξ) +
      (∫ ξ : ℝ in Ioi 0, igd τ v ξ * ((ξ + 1)⁻¹ - 1)) =
      ∫ ξ : ℝ in Ioi 0, igd τ v ξ := by
    have hhalf : IntegrableOn (fun ξ : ℝ => (1 / 2 : ℝ) * igdV τ v ξ) (Ioi 0) volume :=
      (integrableOn_igdV τ hv).const_mul (1 / 2 : ℝ)
    have h12 : IntegrableOn
        (fun ξ : ℝ => igd τ v ξ * ((1 / 2) * ξ + 2 - (ξ + 1)⁻¹) + (1 / 2 : ℝ) * igdV τ v ξ)
        (Ioi 0) volume := hint_mid.add hhalf
    rw [← integral_const_mul (1 / 2 : ℝ), ← integral_add hint_mid hhalf,
      ← integral_add h12 hint_jump]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
    simp only [igd, igdV]
    ring
  linarith

/-! ## Assembly of `IsClassicalSolution` for `fSol` and main disproof -/

lemma isClassicalSolution_fSol :
    IsClassicalSolution cexParams 1 (fun _ => 0) fSol := by
  refine ⟨continuousOn_fSol_closedDomain,
    ⟨12, fun t x v _ _ => ?_⟩,
    fun x v hv t ht => (hasDerivAt_fSol_t ht hv x).differentiableAt.differentiableWithinAt,
    fun t ht => contDiffOn_fSol_spatial ht,
    continuousOn_deriv_t, ?_, continuousOn_deriv_v, ?_, ?_, continuousOn_deriv_vv,
    fun t x v ht hv => jump_integrableOn ht hv x,
    fun t x v ht hv => fSol_pide ht hv x,
    fun x v _ => by simp [fSol, uSol]⟩
  · simp only [fSol]
    rw [abs_of_nonneg (uSol_nonneg (1 - t) v)]
    exact uSol_le_twelve (1 - t) v
  · exact (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ × ℝ => (0 : ℝ)) (openDomain 1)).congr
      fun w _ => deriv_const w.2.1 (uSol (1 - w.1) w.2.2)
  · exact (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ × ℝ => (0 : ℝ)) (openDomain 1)).congr
      fun w _ => deriv_const w.2.1 (deriv (fun u => uSol (1 - w.1) u) w.2.2)
  · exact (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ × ℝ => (0 : ℝ)) (openDomain 1)).congr
      fun w _ => by simp [fSol]

end MO490329Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490329.main) := by
  intro hmain
  have huniq := (hmain MO490329Disproof.cexParams MO490329Disproof.cexParams_isValid
    1 zero_lt_one (fun _ => 0) MO490329Disproof.isBoundedC1_zero).2
  have heq := huniq (fun _ _ _ => 0) MO490329Disproof.fSol
    MO490329Disproof.isClassicalSolution_zero MO490329Disproof.isClassicalSolution_fSol
    0 0 1 zero_lt_one zero_lt_one
  exact (ne_of_gt MO490329Disproof.fSol_zero_zero_one_pos) heq.symm
