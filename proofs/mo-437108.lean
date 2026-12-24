import OMAStatements.S_mo_437108
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace MO437108Proof

open OMA.S_mo_437108 MeasureTheory Filter
open scoped ContDiff Topology

/-! ### Section 1: Explicit lacunary frequencies, disjoint time pulses, and heat modes -/

/-- The bounded domain `Ω₀ = (0, 2π) ⊂ ℝ`. -/
def dom : Set ℝ := Set.Ioo 0 (2 * Real.pi)

lemma two_pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos

lemma interval_eq_Ioo {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in Set.Ioo a b, f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]

lemma isBoundedDomain_dom : IsBoundedDomain dom :=
  ⟨isOpen_Ioo, isConnected_Ioo two_pi_pos, Metric.isBounded_Ioo 0 (2 * Real.pi)⟩

lemma finiteMeasure_dom : IsFiniteMeasure (volume.restrict dom) :=
  ⟨by rw [Measure.restrict_apply_univ, dom, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

lemma volume_dom_toReal : (volume dom).toReal = 2 * Real.pi := by
  rw [dom, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal two_pi_pos.le]

lemma integrableOn_of_inL2 {f : ℝ → ℝ} (hf : InL2 dom f) : IntegrableOn f dom volume := by
  have : IsFiniteMeasure (volume.restrict dom) := finiteMeasure_dom
  exact hf.integrable one_le_two

/-- Lacunary spatial frequency `k_j = 4^(j+1)` and heat eigenvalue `λ_j = 16^(j+1) = k_j²`. -/
def freq (j : ℕ) : ℝ := (4 : ℝ) ^ (j + 1)

def lam (j : ℕ) : ℝ := (16 : ℝ) ^ (j + 1)

def amp (j : ℕ) : ℝ := 1 / (freq j * Real.sqrt ((j : ℝ) + 1))

def tL (j : ℕ) : ℝ := 1 / 2 - 2 / lam j

def tR (j : ℕ) : ℝ := 1 / 2 - 1 / lam j

/-- Continuous tent pulse supported on `[tL j, tR j] ⊂ (0, 1/2)`. -/
def pulse (j : ℕ) (t : ℝ) : ℝ :=
  max 0 (1 - |2 * lam j * (t - tL j) - 1|)

/-- Exact Duhamel heat mode solving `c_j'(t) + λ_j c_j(t) = amp_j · pulse_j(t)`, `c_j(0) = 0`. -/
def mode (j : ℕ) (t : ℝ) : ℝ :=
  amp j * Real.exp (-lam j * t) * ∫ s in (0 : ℝ)..t, Real.exp (lam j * s) * pulse j s

lemma freq_pos (j : ℕ) : 0 < freq j := by unfold freq; positivity

lemma lam_pos (j : ℕ) : 0 < lam j := by unfold lam; positivity

lemma lam_eq_sq (j : ℕ) : lam j = (freq j) ^ 2 := by
  unfold lam freq
  calc (16 : ℝ) ^ (j + 1) = ((4 : ℝ) ^ 2) ^ (j + 1) := by norm_num
    _ = ((4 : ℝ) ^ (j + 1)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]

lemma lam_ge_sixteen (j : ℕ) : (16 : ℝ) ≤ lam j := by
  unfold lam
  calc (16 : ℝ) = (16 : ℝ) ^ 1 := (pow_one 16).symm
    _ ≤ (16 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos j)

lemma sqrt_succ_ge_one (j : ℕ) : (1 : ℝ) ≤ Real.sqrt ((j : ℝ) + 1) := by
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt ((j : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) j])

lemma amp_pos (j : ℕ) : 0 < amp j := by
  unfold amp
  have : 0 < freq j * Real.sqrt ((j : ℝ) + 1) :=
    mul_pos (freq_pos j) (Real.sqrt_pos.mpr (by positivity))
  positivity

lemma amp_le_inv_freq (j : ℕ) : amp j ≤ (1 / 4 : ℝ) ^ (j + 1) := by
  have hf : 0 < freq j := freq_pos j
  have h1 : amp j ≤ 1 / freq j := by
    unfold amp
    exact one_div_le_one_div_of_le hf (le_mul_of_one_le_right hf.le (sqrt_succ_ge_one j))
  refine h1.trans_eq ?_
  unfold freq; rw [one_div_pow]

lemma amp_div_lam_eq (j : ℕ) :
    amp j / lam j = 1 / ((freq j) ^ 3 * Real.sqrt ((j : ℝ) + 1)) := by
  unfold amp; rw [lam_eq_sq, div_div]; ring

lemma amp_div_lam_le (j : ℕ) : amp j / lam j ≤ (1 / 64 : ℝ) ^ (j + 1) := by
  rw [amp_div_lam_eq]
  have hf : 0 < (freq j) ^ 3 := pow_pos (freq_pos j) 3
  have h1 : 1 / ((freq j) ^ 3 * Real.sqrt ((j : ℝ) + 1)) ≤ 1 / (freq j) ^ 3 :=
    one_div_le_one_div_of_le hf (le_mul_of_one_le_right hf.le (sqrt_succ_ge_one j))
  refine h1.trans_eq ?_
  unfold freq
  rw [← pow_mul, mul_comm, pow_mul, one_div_pow]
  norm_num

lemma tL_pos (j : ℕ) : 0 < tL j := by
  unfold tL
  have : 2 / lam j ≤ 2 / 16 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (lam_ge_sixteen j)
  linarith

lemma tL_lt_tR (j : ℕ) : tL j < tR j := by
  unfold tL tR
  have : 1 / lam j < 2 / lam j := div_lt_div_of_pos_right (by norm_num) (lam_pos j)
  linarith

lemma tR_lt_half (j : ℕ) : tR j < 1 / 2 := by
  unfold tR
  have : 0 < 1 / lam j := one_div_pos.mpr (lam_pos j)
  linarith

lemma tR_sub_tL (j : ℕ) : tR j - tL j = 1 / lam j := by unfold tL tR; ring

lemma tR_lt_tL_of_lt {i j : ℕ} (hij : i < j) : tR i < tL j := by
  unfold tR tL
  have hpow : (16 : ℝ) ^ (i + 2) ≤ (16 : ℝ) ^ (j + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hlam : 2 * lam i < lam j := by
    have hp : 0 < (16 : ℝ) ^ (i + 1) := by positivity
    have hs : (16 : ℝ) ^ (i + 2) = 16 * (16 : ℝ) ^ (i + 1) := by rw [pow_succ, mul_comm]
    unfold lam; linarith
  have hdiv : 2 / lam j < 1 / lam i := by
    rw [div_lt_div_iff₀ (lam_pos j) (lam_pos i)]; linarith
  linarith

lemma continuous_pulse (j : ℕ) : Continuous (pulse j) := by
  unfold pulse
  exact continuous_const.max (continuous_const.sub (by fun_prop))

lemma pulse_nonneg (j : ℕ) (t : ℝ) : 0 ≤ pulse j t := le_max_left 0 _

lemma pulse_le_one (j : ℕ) (t : ℝ) : pulse j t ≤ 1 :=
  max_le (by norm_num) (sub_le_self 1 (abs_nonneg _))

lemma pulse_eq_zero_of_le {j : ℕ} {t : ℝ} (ht : t ≤ tL j) : pulse j t = 0 := by
  unfold pulse
  have h1 : 2 * lam j * (t - tL j) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [lam_pos j]) (sub_nonpos.mpr ht)
  have h2 : 1 ≤ |2 * lam j * (t - tL j) - 1| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  exact max_eq_left (by linarith)

lemma pulse_eq_zero_of_ge {j : ℕ} {t : ℝ} (ht : tR j ≤ t) : pulse j t = 0 := by
  unfold pulse
  have hsub : 1 / lam j ≤ t - tL j := by linarith [tR_sub_tL j]
  have h1 : 2 ≤ 2 * lam j * (t - tL j) := by
    have := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 2 * lam j by linarith [lam_pos j])
    have hc : 2 * lam j * (1 / lam j) = 2 := by field_simp [(lam_pos j).ne']
    linarith
  have h2 : 1 ≤ |2 * lam j * (t - tL j) - 1| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  exact max_eq_left (by linarith)

lemma pulse_disjoint {i j : ℕ} (hij : i ≠ j) (t : ℝ) :
    pulse i t = 0 ∨ pulse j t = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · by_cases ht : tR i ≤ t
    · exact Or.inl (pulse_eq_zero_of_ge ht)
    · exact Or.inr (pulse_eq_zero_of_le ((not_le.mp ht).trans (tR_lt_tL_of_lt h)).le)
  · by_cases ht : tR j ≤ t
    · exact Or.inr (pulse_eq_zero_of_ge ht)
    · exact Or.inl (pulse_eq_zero_of_le ((not_le.mp ht).trans (tR_lt_tL_of_lt h)).le)

lemma pulse_ge_half {j : ℕ} {t : ℝ}
    (h1 : tL j + 1 / (4 * lam j) ≤ t) (h2 : t ≤ tL j + 3 / (4 * lam j)) :
    1 / 2 ≤ pulse j t := by
  unfold pulse
  refine le_trans ?_ (le_max_right 0 _)
  have hl : 0 < lam j := lam_pos j
  have ha : 1 / 2 ≤ 2 * lam j * (t - tL j) := by
    have := mul_le_mul_of_nonneg_left (show 1 / (4 * lam j) ≤ t - tL j by linarith)
      (show 0 ≤ 2 * lam j by linarith)
    have hc : 2 * lam j * (1 / (4 * lam j)) = 1 / 2 := by field_simp [hl.ne']; ring
    linarith
  have hb : 2 * lam j * (t - tL j) ≤ 3 / 2 := by
    have := mul_le_mul_of_nonneg_left (show t - tL j ≤ 3 / (4 * lam j) by linarith)
      (show 0 ≤ 2 * lam j by linarith)
    have hc : 2 * lam j * (3 / (4 * lam j)) = 3 / 2 := by field_simp [hl.ne']; ring
    linarith
  have habs : |2 * lam j * (t - tL j) - 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

lemma hasDerivAt_mode (j : ℕ) (t : ℝ) :
    HasDerivAt (mode j) (-lam j * mode j t + amp j * pulse j t) t := by
  let g : ℝ → ℝ := fun s => Real.exp (lam j * s) * pulse j s
  have hg : Continuous g :=
    (by fun_prop : Continuous fun s => Real.exp (lam j * s)).mul (continuous_pulse j)
  have hI : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hE : HasDerivAt (fun r => amp j * Real.exp (-lam j * r))
      (amp j * (Real.exp (-lam j * t) * (-lam j))) t := by
    have h1 : HasDerivAt (fun r => -lam j * r) (-lam j) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam j)
    exact (h1.exp).const_mul (amp j)
  refine (hE.mul hI).congr_deriv ?_
  have hexp : Real.exp (-lam j * t) * Real.exp (lam j * t) = 1 := by
    rw [← Real.exp_add]; simp
  dsimp only [g, mode]
  calc amp j * (Real.exp (-lam j * t) * -lam j) * (∫ s in (0 : ℝ)..t, g s) +
        amp j * Real.exp (-lam j * t) * (Real.exp (lam j * t) * pulse j t)
      = -lam j * (amp j * Real.exp (-lam j * t) * ∫ s in (0 : ℝ)..t, g s) +
        amp j * (Real.exp (-lam j * t) * Real.exp (lam j * t)) * pulse j t := by ring
    _ = _ := by rw [hexp, mul_one]

lemma continuous_mode (j : ℕ) : Continuous (mode j) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_mode j t).continuousAt

lemma mode_eq_zero_of_le {j : ℕ} {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ tL j) : mode j t = 0 := by
  unfold mode
  have hint : (∫ s in (0 : ℝ)..t, Real.exp (lam j * s) * pulse j s) = 0 := by
    rw [intervalIntegral.integral_of_le h0]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
    rw [pulse_eq_zero_of_le (hs.2.trans ht), mul_zero]
  rw [hint, mul_zero]

lemma mode_nonneg {j : ℕ} {t : ℝ} (h0 : 0 ≤ t) : 0 ≤ mode j t := by
  unfold mode
  refine mul_nonneg (mul_nonneg (amp_pos j).le (Real.exp_pos _).le) ?_
  exact intervalIntegral.integral_nonneg h0 fun s _ =>
    mul_nonneg (Real.exp_pos _).le (pulse_nonneg j s)

lemma integral_pulse_exp_le (j : ℕ) {t : ℝ} (h0 : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, Real.exp (lam j * s) * pulse j s) ≤
      Real.exp (lam j * min t (tR j)) / lam j := by
  let g : ℝ → ℝ := fun s => Real.exp (lam j * s) * pulse j s
  have hg : Continuous g :=
    (by fun_prop : Continuous fun s => Real.exp (lam j * s)).mul (continuous_pulse j)
  by_cases htL : t ≤ tL j
  · have h0i : (∫ s in (0 : ℝ)..t, g s) = 0 := by
      rw [intervalIntegral.integral_of_le h0]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => by
        simp [g, pulse_eq_zero_of_le (hs.2.trans htL)]
    rw [h0i]; exact div_nonneg (Real.exp_pos _).le (lam_pos j).le
  · push Not at htL
    let b := min t (tR j)
    have hL0 : 0 ≤ tL j := (tL_pos j).le
    have hLb : tL j ≤ b := le_min htL.le (tL_lt_tR j).le
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) 0 (tL j)) (hg.intervalIntegrable (μ := volume) (tL j) t)).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) (tL j) b) (hg.intervalIntegrable (μ := volume) b t)).symm
    have hz1 : (∫ s in (0 : ℝ)..tL j, g s) = 0 := by
      rw [intervalIntegral.integral_of_le hL0]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => by
        simp [g, pulse_eq_zero_of_le hs.2]
    have hz2 : (∫ s in b..t, g s) = 0 := by
      by_cases htr : t ≤ tR j
      · have : b = t := min_eq_left htr
        rw [this, intervalIntegral.integral_same]
      · push Not at htr
        have hbR : b = tR j := min_eq_right htr.le
        rw [hbR, intervalIntegral.integral_of_le htr.le]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => by
          simp [g, pulse_eq_zero_of_ge hs.1.le]
    rw [hsplit1, hz1, zero_add, hsplit2, hz2, add_zero]
    have hbound : (∫ s in tL j..b, g s) ≤ ∫ _ in tL j..b, Real.exp (lam j * b) := by
      refine intervalIntegral.integral_mono_on hLb (hg.intervalIntegrable _ _)
        intervalIntegrable_const fun s hs => ?_
      dsimp only [g]
      calc Real.exp (lam j * s) * pulse j s
          ≤ Real.exp (lam j * s) * 1 :=
            mul_le_mul_of_nonneg_left (pulse_le_one j s) (Real.exp_pos _).le
        _ = Real.exp (lam j * s) := mul_one _
        _ ≤ Real.exp (lam j * b) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (lam_pos j).le)
    have hlen : b - tL j ≤ 1 / lam j := by linarith [min_le_right t (tR j), tR_sub_tL j]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
    refine hbound.trans ?_
    calc (b - tL j) * Real.exp (lam j * b)
        ≤ (1 / lam j) * Real.exp (lam j * b) :=
          mul_le_mul_of_nonneg_right hlen (Real.exp_pos _).le
      _ = Real.exp (lam j * min t (tR j)) / lam j := by dsimp only [b]; ring

lemma mode_le {j : ℕ} {t : ℝ} (h0 : 0 ≤ t) : mode j t ≤ amp j / lam j := by
  unfold mode
  have h1 := integral_pulse_exp_le j h0
  have h2 : Real.exp (-lam j * t) * (Real.exp (lam j * min t (tR j)) / lam j) ≤ 1 / lam j := by
    rw [← mul_div_assoc, ← Real.exp_add]
    have hneg : -lam j * t + lam j * min t (tR j) ≤ 0 := by
      nlinarith [lam_pos j, min_le_left t (tR j)]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr hneg) (lam_pos j).le
  calc amp j * Real.exp (-lam j * t) * (∫ s in (0 : ℝ)..t, Real.exp (lam j * s) * pulse j s)
      ≤ amp j * Real.exp (-lam j * t) * (Real.exp (lam j * min t (tR j)) / lam j) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (amp_pos j).le (Real.exp_pos _).le)
    _ = amp j * (Real.exp (-lam j * t) * (Real.exp (lam j * min t (tR j)) / lam j)) :=
        mul_assoc _ _ _
    _ ≤ amp j * (1 / lam j) := mul_le_mul_of_nonneg_left h2 (amp_pos j).le
    _ = amp j / lam j := mul_one_div _ _

lemma mode_le_after_tR {j : ℕ} {t : ℝ} (ht : tR j ≤ t) :
    mode j t ≤ (amp j / lam j) * Real.exp (-lam j * (t - tR j)) := by
  have h0 : 0 ≤ t := ((tL_pos j).trans (tL_lt_tR j)).le.trans ht
  unfold mode
  have h1 := integral_pulse_exp_le j h0
  rw [min_eq_right ht] at h1
  calc amp j * Real.exp (-lam j * t) * (∫ s in (0 : ℝ)..t, Real.exp (lam j * s) * pulse j s)
      ≤ amp j * Real.exp (-lam j * t) * (Real.exp (lam j * tR j) / lam j) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (amp_pos j).le (Real.exp_pos _).le)
    _ = (amp j / lam j) * (Real.exp (-lam j * t) * Real.exp (lam j * tR j)) := by ring
    _ = (amp j / lam j) * Real.exp (-lam j * (t - tR j)) := by
        rw [← Real.exp_add]; congr 2; ring

lemma mode_mul_pow_le (j : ℕ) {t : ℝ} (h0 : 0 ≤ t) :
    |mode j t| ≤ (1 / 64 : ℝ) ^ (j + 1) ∧
    |mode j t * freq j| ≤ (1 / 16 : ℝ) ^ (j + 1) ∧
    |mode j t * (freq j) ^ 2| ≤ (1 / 4 : ℝ) ^ (j + 1) := by
  have hnn : 0 ≤ mode j t := mode_nonneg h0
  have hm : mode j t ≤ (1 / 64 : ℝ) ^ (j + 1) := (mode_le h0).trans (amp_div_lam_le j)
  have hf : 0 < freq j := freq_pos j
  refine ⟨by rw [abs_of_nonneg hnn]; exact hm, ?_, ?_⟩
  · rw [abs_of_nonneg (mul_nonneg hnn hf.le)]
    calc mode j t * freq j ≤ (1 / 64 : ℝ) ^ (j + 1) * (4 : ℝ) ^ (j + 1) :=
          mul_le_mul_of_nonneg_right hm hf.le
      _ = (1 / 16 : ℝ) ^ (j + 1) := by rw [← mul_pow]; norm_num
  · rw [abs_of_nonneg (mul_nonneg hnn (sq_nonneg _))]
    calc mode j t * (freq j) ^ 2 ≤ (1 / 64 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (j + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right hm (sq_nonneg _)
      _ = (1 / 64 : ℝ) ^ (j + 1) * (16 : ℝ) ^ (j + 1) := by
          congr 1; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ = (1 / 4 : ℝ) ^ (j + 1) := by rw [← mul_pow]; norm_num

lemma mode_freq_cube_le_one (j : ℕ) {t : ℝ} (h0 : 0 ≤ t) :
    mode j t * (freq j) ^ 3 ≤ 1 := by
  calc mode j t * (freq j) ^ 3 ≤ (amp j / lam j) * (freq j) ^ 3 :=
        mul_le_mul_of_nonneg_right (mode_le h0) (pow_nonneg (freq_pos j).le 3)
    _ = 1 / Real.sqrt ((j : ℝ) + 1) := by
        rw [amp_div_lam_eq]
        have hfp : freq j ≠ 0 := (freq_pos j).ne'
        have hsr : Real.sqrt ((j : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hfp, hsr]
    _ ≤ 1 := div_le_one_of_le₀ (sqrt_succ_ge_one j) (Real.sqrt_nonneg _)

lemma summable_pow_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ => r ^ (j + 1)) :=
  (summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective

lemma nat_le_sixteen_pow_succ (j : ℕ) : (j : ℝ) ≤ lam j := by
  unfold lam
  have hnat : j ≤ 16 ^ (j + 1) :=
    (Nat.lt_succ_self j).le.trans (Nat.lt_pow_self (a := 16) (by norm_num)).le
  exact_mod_cast hnat

lemma summable_mode_cube_of_ne_half {t : ℝ} (h0 : 0 ≤ t) (hne : t ≠ 1 / 2) :
    Summable (fun j : ℕ => mode j t * (freq j) ^ 3) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hδ : 0 < 1 / 2 - t := by linarith
    refine summable_of_ne_finset_zero (s := Finset.range (Nat.ceil (2 / (1 / 2 - t))))
      fun j hj => ?_
    rw [Finset.mem_range, not_lt] at hj
    have hlj : 2 / (1 / 2 - t) ≤ lam j :=
      (Nat.le_ceil _).trans ((Nat.cast_le.mpr hj).trans (nat_le_sixteen_pow_succ j))
    have htL : t ≤ tL j := by
      unfold tL
      have : 2 / lam j ≤ 1 / 2 - t := by
        rw [div_le_iff₀ (lam_pos j)]
        have := mul_le_mul_of_nonneg_right hlj hδ.le
        rw [div_mul_cancel₀ _ hδ.ne'] at this; linarith
      linarith
    rw [mode_eq_zero_of_le h0 htL, zero_mul]
  · have hδ : 0 < t - 1 / 2 := by linarith
    have hgeom : Summable (fun j : ℕ => (1 / (t - 1 / 2)) * (1 / 16 : ℝ) ^ (j + 1)) :=
      (summable_pow_succ (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le
      (fun j => mul_nonneg (mode_nonneg h0) (pow_nonneg (freq_pos j).le 3)) (fun j => ?_) hgeom
    have htR : tR j ≤ t := (tR_lt_half j).le.trans hgt.le
    have h1 := mul_le_mul_of_nonneg_right (mode_le_after_tR htR) (pow_nonneg (freq_pos j).le 3)
    have h2 : (amp j / lam j) * (freq j) ^ 3 ≤ 1 := by
      have heq : (amp j / lam j) * (freq j) ^ 3 = 1 / Real.sqrt ((j : ℝ) + 1) := by
        rw [amp_div_lam_eq, one_div_mul_eq_div,
            div_eq_div_iff ((mul_pos (pow_pos (freq_pos j) 3) (Real.sqrt_pos.mpr (by positivity))).ne') (Real.sqrt_pos.mpr (by positivity)).ne']; ring
      rw [heq]; exact div_le_one_of_le₀ (sqrt_succ_ge_one j) (Real.sqrt_nonneg _)
    have hexp : Real.exp (-lam j * (t - tR j)) ≤ (1 / (t - 1 / 2)) * (1 / 16 : ℝ) ^ (j + 1) := by
      have hpos : 0 < lam j * (t - 1 / 2) := mul_pos (lam_pos j) hδ
      have hle1 : lam j * (t - 1 / 2) ≤ lam j * (t - tR j) :=
        mul_le_mul_of_nonneg_left (by linarith [tR_lt_half j]) (lam_pos j).le
      have hle2 : lam j * (t - tR j) ≤ Real.exp (lam j * (t - tR j)) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      rw [neg_mul, Real.exp_neg]
      calc (Real.exp (lam j * (t - tR j)))⁻¹
          ≤ (lam j * (t - 1 / 2))⁻¹ := inv_anti₀ hpos (hle1.trans hle2)
        _ = (1 / (t - 1 / 2)) * (1 / 16 : ℝ) ^ (j + 1) := by
            unfold lam; rw [one_div_pow]; field_simp [hδ.ne']
    calc mode j t * (freq j) ^ 3
        ≤ ((amp j / lam j) * (freq j) ^ 3) * Real.exp (-lam j * (t - tR j)) := by linarith
      _ ≤ 1 * ((1 / (t - 1 / 2)) * (1 / 16 : ℝ) ^ (j + 1)) :=
          mul_le_mul h2 hexp (Real.exp_pos _).le zero_le_one
      _ = _ := one_mul _

lemma integral_mode_cube_sq_le (j : ℕ) :
    (∫ t in Set.Ioo (0 : ℝ) 1, (mode j t * (freq j) ^ 3) ^ 2) ≤
      2 * (1 / 16 : ℝ) ^ (j + 1) := by
  let F : ℝ → ℝ := fun t => (mode j t * (freq j) ^ 3) ^ 2
  have hFc : Continuous F := ((continuous_mode j).mul continuous_const).pow 2
  have hL0 : 0 ≤ tL j := (tL_pos j).le
  have hLR : tL j ≤ tR j := (tL_lt_tR j).le
  have hR1 : tR j ≤ 1 := (tR_lt_half j).le.trans (by norm_num)
  rw [interval_eq_Ioo (by norm_num : (0 : ℝ) ≤ 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable 0 (tL j))
        (hFc.intervalIntegrable (tL j) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable (tL j) (tR j))
        (hFc.intervalIntegrable (tR j) 1)]
  have hI1 : (∫ t in (0 : ℝ)..tL j, F t) = 0 := by
    rw [intervalIntegral.integral_of_le hL0]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
      simp [F, mode_eq_zero_of_le ht.1.le ht.2]
  have hI2 : (∫ t in tL j..tR j, F t) ≤ 1 / lam j := by
    calc (∫ t in tL j..tR j, F t) ≤ ∫ _ in tL j..tR j, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on hLR (hFc.intervalIntegrable _ _)
            intervalIntegrable_const fun t ht => ?_
          have h0 : 0 ≤ mode j t * (freq j) ^ 3 :=
            mul_nonneg (mode_nonneg (hL0.trans ht.1)) (pow_nonneg (freq_pos j).le 3)
          have h1 : mode j t * (freq j) ^ 3 ≤ 1 := mode_freq_cube_le_one j (hL0.trans ht.1)
          dsimp only [F]; nlinarith
      _ = 1 / lam j := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, tR_sub_tL]
  have hI3 : (∫ t in tR j..1, F t) ≤ 1 / lam j := by
    let G : ℝ → ℝ := fun t => (-1 / (2 * lam j)) * Real.exp (-2 * lam j * (t - tR j))
    let g : ℝ → ℝ := fun t => Real.exp (-2 * lam j * (t - tR j))
    have hderiv : ∀ t ∈ Set.uIcc (tR j) 1, HasDerivAt G (g t) t := fun t _ => by
      have h1 : HasDerivAt (fun s => -2 * lam j * (s - tR j)) (-2 * lam j) t := by
        simpa using ((hasDerivAt_id t).sub_const (tR j)).const_mul (-2 * lam j)
      refine (h1.exp.const_mul (-1 / (2 * lam j))).congr_deriv ?_
      dsimp only [g]; field_simp [(lam_pos j).ne']
    have hg_int : (∫ t in tR j..1, g t) = G 1 - G (tR j) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous g).intervalIntegrable _ _)
    have hle : (∫ t in tR j..1, F t) ≤ ∫ t in tR j..1, g t := by
      refine intervalIntegral.integral_mono_on hR1 (hFc.intervalIntegrable _ _)
        ((by fun_prop : Continuous g).intervalIntegrable _ _) fun t ht => ?_
      have hnn : 0 ≤ mode j t * (freq j) ^ 3 :=
        mul_nonneg (mode_nonneg (hL0.trans (hLR.trans ht.1))) (pow_nonneg (freq_pos j).le 3)
      have hm := mul_le_mul_of_nonneg_right (mode_le_after_tR ht.1)
        (pow_nonneg (freq_pos j).le 3)
      have hc : (amp j / lam j) * (freq j) ^ 3 ≤ 1 := by
        have heq : (amp j / lam j) * (freq j) ^ 3 = 1 / Real.sqrt ((j : ℝ) + 1) := by
          rw [amp_div_lam_eq, one_div_mul_eq_div,
              div_eq_div_iff ((mul_pos (pow_pos (freq_pos j) 3) (Real.sqrt_pos.mpr (by positivity))).ne') (Real.sqrt_pos.mpr (by positivity)).ne']; ring
        rw [heq]; exact div_le_one_of_le₀ (sqrt_succ_ge_one j) (Real.sqrt_nonneg _)
      have hbd : mode j t * (freq j) ^ 3 ≤ Real.exp (-lam j * (t - tR j)) := by
        calc mode j t * (freq j) ^ 3
            ≤ ((amp j / lam j) * (freq j) ^ 3) * Real.exp (-lam j * (t - tR j)) := by linarith
          _ ≤ 1 * Real.exp (-lam j * (t - tR j)) :=
              mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
          _ = _ := one_mul _
      refine (pow_le_pow_left₀ hnn hbd 2).trans_eq ?_
      dsimp only [g]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    refine hle.trans (hg_int.trans_le ?_)
    have hG1 : G 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith [lam_pos j]))
      (Real.exp_pos _).le
    have hGR : G (tR j) = -(1 / (2 * lam j)) := by simp [G, neg_div]
    rw [hGR]
    have : 1 / (2 * lam j) ≤ 1 / lam j :=
      div_le_div_of_nonneg_left (by norm_num) (lam_pos j) (by linarith [lam_pos j])
    linarith
  have hinv : 1 / lam j = (1 / 16 : ℝ) ^ (j + 1) := by unfold lam; rw [one_div_pow]
  rw [hinv] at hI2 hI3; linarith

/-- Harmonic lower bound at the strict interior time `t = 1/2`. -/
lemma mode_half_lower (j : ℕ) :
    (Real.exp (-2) / 4) ^ 2 * (1 / ((j : ℝ) + 1)) ≤
      (mode j (1 / 2) * (freq j) ^ 3) ^ 2 := by
  let a := tL j + 1 / (4 * lam j)
  let b := tL j + 3 / (4 * lam j)
  have hl : 0 < lam j := lam_pos j
  have h0a : 0 ≤ a := by have := tL_pos j; positivity
  have hab : a ≤ b := by
    have : 1 / (4 * lam j) ≤ 3 / (4 * lam j) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hbhalf : b ≤ 1 / 2 := by
    have hR : b ≤ tR j := by
      have : 3 / (4 * lam j) ≤ 1 / lam j := by
        rw [div_le_div_iff₀ (by positivity) hl]; linarith
      dsimp only [b]; linarith [tR_sub_tL j]
    exact hR.trans (tR_lt_half j).le
  let g : ℝ → ℝ := fun s => Real.exp (lam j * s) * pulse j s
  have hg : Continuous g :=
    (by fun_prop : Continuous fun s => Real.exp (lam j * s)).mul (continuous_pulse j)
  have hnn : ∀ s, 0 ≤ g s := fun s => mul_nonneg (Real.exp_pos _).le (pulse_nonneg j s)
  have hsub : (∫ s in a..b, g s) ≤ ∫ s in (0 : ℝ)..(1 / 2), g s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 a)
          (hg.intervalIntegrable a (1 / 2)),
        ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable a b)
          (hg.intervalIntegrable b (1 / 2))]
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..a, g s := intervalIntegral.integral_nonneg h0a fun s _ => hnn s
    have h2 : 0 ≤ ∫ s in b..(1 / 2), g s :=
      intervalIntegral.integral_nonneg hbhalf fun s _ => hnn s
    linarith
  have hlow : (Real.exp (lam j * (1 / 2) - 2) / 2) * (1 / (2 * lam j)) ≤ ∫ s in a..b, g s := by
    have hba : b - a = 1 / (2 * lam j) := by dsimp only [a, b]; field_simp [hl.ne']; ring
    calc (Real.exp (lam j * (1 / 2) - 2) / 2) * (1 / (2 * lam j))
        = ∫ _ in a..b, Real.exp (lam j * (1 / 2) - 2) / 2 := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hba, mul_comm]
      _ ≤ ∫ s in a..b, g s := by
            refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
              (hg.intervalIntegrable a b) fun s hs => ?_
            have hp : 1 / 2 ≤ pulse j s := pulse_ge_half hs.1 hs.2
            have he : Real.exp (lam j * (1 / 2) - 2) ≤ Real.exp (lam j * s) := by
              refine Real.exp_le_exp.mpr ?_
              have hq : 0 ≤ 1 / (4 * lam j) := by positivity
              have hLa : tL j ≤ a := by dsimp only [a]; linarith
              have hLs : tL j ≤ s := hLa.trans hs.1
              have hmul := mul_le_mul_of_nonneg_left hLs hl.le
              have hc : lam j * tL j = lam j * (1 / 2) - 2 := by
                unfold tL; field_simp [hl.ne']
              linarith
            dsimp only [g]
            calc Real.exp (lam j * (1 / 2) - 2) / 2
                = Real.exp (lam j * (1 / 2) - 2) * (1 / 2) := by ring
              _ ≤ Real.exp (lam j * s) * pulse j s :=
                  mul_le_mul he hp (by norm_num) (Real.exp_pos _).le
  have hmode : (Real.exp (-2) / 4) * (amp j / lam j) ≤ mode j (1 / 2) := by
    unfold mode
    have := mul_le_mul_of_nonneg_left (hlow.trans hsub)
      (mul_nonneg (amp_pos j).le (Real.exp_pos (-lam j * (1 / 2))).le)
    refine (le_of_eq ?_).trans this
    have hexp : Real.exp (-lam j * (1 / 2)) * Real.exp (lam j * (1 / 2) - 2) = Real.exp (-2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Real.exp (-2) / 4) * (amp j / lam j)
        = amp j * (Real.exp (-lam j * (1 / 2)) * Real.exp (lam j * (1 / 2) - 2)) *
            (1 / (4 * lam j)) := by rw [hexp]; ring
      _ = amp j * Real.exp (-lam j * (1 / 2)) *
            (Real.exp (lam j * (1 / 2) - 2) / 2 * (1 / (2 * lam j))) := by
            field_simp [hl.ne']; ring
  have hprod : (Real.exp (-2) / 4) / Real.sqrt ((j : ℝ) + 1) ≤ mode j (1 / 2) * (freq j) ^ 3 := by
    have := mul_le_mul_of_nonneg_right hmode (pow_nonneg (freq_pos j).le 3)
    refine le_trans ?_ this
    rw [amp_div_lam_eq]
    have hfp : freq j ≠ 0 := (freq_pos j).ne'
    have hsr : Real.sqrt ((j : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    refine le_of_eq ?_
    field_simp [hfp, hsr]
  have hpos : 0 ≤ (Real.exp (-2) / 4) / Real.sqrt ((j : ℝ) + 1) := by positivity
  refine (le_of_eq ?_).trans (pow_le_pow_left₀ hpos hprod 2)
  rw [div_pow (Real.exp (-2) / 4), Real.sq_sqrt (by positivity)]; ring

/-! ### Section 2: Helpers for weak derivatives, uniform `tsum`, and trigonometric integrals -/

lemma isH1Pair_of_hasDerivAt {f df : ℝ → ℝ}
    (hf_cont : Continuous f) (hdf_cont : Continuous df)
    (hderiv : ∀ x : ℝ, HasDerivAt f (df x) x) :
    IsH1Pair dom f df := by
  have hL2 : ∀ g : ℝ → ℝ, Continuous g → InL2 dom g := fun g hg => by
    have : IsFiniteMeasure (volume.restrict dom) := finiteMeasure_dom
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg.continuousOn : ContinuousOn g (Set.Icc 0 (2 * Real.pi)))
    exact MemLp.of_bound hg.aestronglyMeasurable C
      ((ae_restrict_mem isOpen_Ioo.measurableSet).mono fun x hx => hC x ⟨hx.1.le, hx.2.le⟩)
  refine ⟨hL2 f hf_cont, hL2 df hdf_cont, fun φ hφ _ hsupp => ?_⟩
  have hφ0 : φ 0 = 0 := by
    by_contra hne
    exact lt_irrefl (0 : ℝ) (hsupp (subset_closure (Function.mem_support.mpr hne))).1
  have hφ2 : φ (2 * Real.pi) = 0 := by
    by_contra hne
    exact lt_irrefl _ (hsupp (subset_closure (Function.mem_support.mpr hne))).2
  have hφd : ∀ x : ℝ, HasDerivAt φ (deriv φ x) x := fun x =>
    (hφ.differentiable (by simp)).differentiableAt.hasDerivAt
  have hφdc : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hprod : ∀ x ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt (fun y => f y * φ y) (df x * φ x + f x * deriv φ x) x :=
    fun x _ => (hderiv x).mul (hφd x)
  have hi1 : IntervalIntegrable (fun x => df x * φ x) volume 0 (2 * Real.pi) :=
    (hdf_cont.mul hφ.continuous).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => f x * deriv φ x) volume 0 (2 * Real.pi) :=
    (hf_cont.mul hφdc).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hi1.add hi2)
  rw [hφ0, hφ2, mul_zero, mul_zero, sub_self, intervalIntegral.integral_add hi1 hi2] at hftc
  rw [dom, interval_eq_Ioo two_pi_pos.le, interval_eq_Ioo two_pi_pos.le]
  linarith

lemma continuous_tsum_of_bound {g : ℕ → ℝ → ℝ} {M : ℕ → ℝ}
    (hg : ∀ j, Continuous (g j)) (hM : Summable M) (hbd : ∀ j x, |g j x| ≤ M j) :
    Continuous (fun x => ∑' j, g j x) :=
  continuous_tsum hg hM fun j x => by simpa only [Real.norm_eq_abs] using hbd j x

lemma hasDerivAt_tsum_of_bound {g dg : ℕ → ℝ → ℝ} {M M' : ℕ → ℝ}
    (hM : Summable M) (hM' : Summable M')
    (hbd : ∀ j x, |g j x| ≤ M j) (hbd' : ∀ j x, |dg j x| ≤ M' j)
    (hderiv : ∀ j x, HasDerivAt (g j) (dg j x) x) (x₀ : ℝ) :
    HasDerivAt (fun x => ∑' j, g j x) (∑' j, dg j x₀) x₀ := by
  have hsum : ∀ x, Summable (fun j => g j x) := fun x =>
    Summable.of_norm_bounded hM fun j => by simpa only [Real.norm_eq_abs] using hbd j x
  have hsum' : ∀ x, Summable (fun j => dg j x) := fun x =>
    Summable.of_norm_bounded hM' fun j => by simpa only [Real.norm_eq_abs] using hbd' j x
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have htail : Tendsto (fun N : ℕ => ∑' j, M' (j + N)) atTop (nhds 0) := by
    have h2 : ∀ N : ℕ, ∑' j, M' (j + N) = (∑' j, M' j) - ∑ j ∈ Finset.range N, M' j :=
      fun N => eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (hM'.sum_add_tsum_nat_add N))
    have h0 := (tendsto_const_nhds (x := ∑' j, M' j)).sub hM'.hasSum.tendsto_sum_nat
    rw [sub_self] at h0; exact h0.congr fun N => (h2 N).symm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail (ε / 4) (by linarith)
  have hMN : ∑' j, M' (j + N) < ε / 4 := by
    have h := hN N le_rfl
    have hnn : 0 ≤ ∑' j, M' (j + N) :=
      tsum_nonneg fun j => (abs_nonneg _).trans (hbd' (j + N) 0)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
  have hfin : HasDerivAt (fun x => ∑ j ∈ Finset.range N, g j x)
      (∑ j ∈ Finset.range N, dg j x₀) x₀ := by
    exact HasDerivAt.fun_sum fun j (_ : j ∈ Finset.range N) => hderiv j x₀
  obtain ⟨δ, hδ, hδ_cl⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope_zero.mp hfin) (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun h hh_ne hh_dist => ?_⟩
  have hne : h ≠ 0 := Set.mem_compl_singleton_iff.mp hh_ne
  have hfin_d : |h⁻¹ * ((∑ j ∈ Finset.range N, g j (x₀ + h)) -
        ∑ j ∈ Finset.range N, g j x₀) - ∑ j ∈ Finset.range N, dg j x₀| < ε / 2 := by
    simpa only [Real.dist_eq, smul_eq_mul] using hδ_cl hh_ne hh_dist
  have hmvt : ∀ j : ℕ, |h⁻¹ * (g j (x₀ + h) - g j x₀)| ≤ M' j := fun j => by
    have hsub : |g j (x₀ + h) - g j x₀| ≤ M' j * |h| := by
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
        (fun y _ => (hderiv j y).hasDerivWithinAt)
        (fun y _ => by simpa only [Real.norm_eq_abs] using hbd' j y)
        convex_univ (Set.mem_univ x₀) (Set.mem_univ (x₀ + h))
      simpa only [Real.norm_eq_abs, add_sub_cancel_left] using this
    rw [abs_mul, abs_inv]
    calc |h|⁻¹ * |g j (x₀ + h) - g j x₀| ≤ |h|⁻¹ * (M' j * |h|) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (abs_nonneg h))
      _ = M' j := by field_simp [(abs_pos.mpr hne).ne']
  have hM'N : Summable (fun j => M' (j + N)) := hM'.comp_injective (add_left_injective N)
  have hdecomp : h⁻¹ * ((∑' j, g j (x₀ + h)) - ∑' j, g j x₀) - (∑' j, dg j x₀) =
      (h⁻¹ * ((∑ j ∈ Finset.range N, g j (x₀ + h)) - ∑ j ∈ Finset.range N, g j x₀) -
        ∑ j ∈ Finset.range N, dg j x₀) +
      (∑' j, h⁻¹ * (g (j + N) (x₀ + h) - g (j + N) x₀)) -
      (∑' j, dg (j + N) x₀) := by
    have hs1 := (Summable.sum_add_tsum_nat_add N (hsum (x₀ + h))).symm
    have hs2 := (Summable.sum_add_tsum_nat_add N (hsum x₀)).symm
    have hs3 := (Summable.sum_add_tsum_nat_add N (hsum' x₀)).symm
    have hsub_s : (∑' j, g (j + N) (x₀ + h)) - ∑' j, g (j + N) x₀ =
        ∑' j, (g (j + N) (x₀ + h) - g (j + N) x₀) :=
      (((hsum (x₀ + h)).comp_injective (add_left_injective N)).tsum_sub
        ((hsum x₀).comp_injective (add_left_injective N))).symm
    rw [hs1, hs2, hs3]
    have hlin : h⁻¹ * ((∑ i ∈ Finset.range N, g i (x₀ + h) + ∑' i, g (i + N) (x₀ + h)) -
          (∑ i ∈ Finset.range N, g i x₀ + ∑' i, g (i + N) x₀)) =
        h⁻¹ * ((∑ i ∈ Finset.range N, g i (x₀ + h)) - ∑ i ∈ Finset.range N, g i x₀) +
        h⁻¹ * ((∑' i, g (i + N) (x₀ + h)) - ∑' i, g (i + N) x₀) := by ring
    rw [hlin, hsub_s, ← tsum_mul_left]; ring
  have hsn1 : Summable (fun j => ‖h⁻¹ * (g (j + N) (x₀ + h) - g (j + N) x₀)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by simpa only [Real.norm_eq_abs] using hmvt (j + N)) hM'N
  have ht1 : |∑' j, h⁻¹ * (g (j + N) (x₀ + h) - g (j + N) x₀)| ≤ ∑' j, M' (j + N) := by
    simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm hsn1).trans
      (hsn1.tsum_le_tsum (fun j => by rw [Real.norm_eq_abs]; exact hmvt (j + N)) hM'N)
  have hsn2 : Summable (fun j => ‖dg (j + N) x₀‖) :=
    ((hsum' x₀).comp_injective (add_left_injective N)).norm
  have ht2 : |∑' j, dg (j + N) x₀| ≤ ∑' j, M' (j + N) := by
    simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm hsn2).trans
      (hsn2.tsum_le_tsum (fun j => by rw [Real.norm_eq_abs]; exact hbd' (j + N) x₀) hM'N)
  rw [Real.dist_eq, smul_eq_mul, hdecomp]
  have htri1 := abs_sub
    ((h⁻¹ * ((∑ j ∈ Finset.range N, g j (x₀ + h)) - ∑ j ∈ Finset.range N, g j x₀) -
      ∑ j ∈ Finset.range N, dg j x₀) +
      ∑' j, h⁻¹ * (g (j + N) (x₀ + h) - g (j + N) x₀))
    (∑' j, dg (j + N) x₀)
  have htri2 := abs_add_le
    (h⁻¹ * ((∑ j ∈ Finset.range N, g j (x₀ + h)) - ∑ j ∈ Finset.range N, g j x₀) -
      ∑ j ∈ Finset.range N, dg j x₀)
    (∑' j, h⁻¹ * (g (j + N) (x₀ + h) - g (j + N) x₀))
  linarith

lemma contTimeL2_of_tsum {g : ℕ → ℝ → ℝ → ℝ} {M : ℕ → ℝ}
    (hM : Summable M) (hbd : ∀ j x, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g j x t| ≤ M j)
    (hcont_x : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (fun x => g j x t))
    (hunif_t : ∀ j, ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, ∀ ε > 0, ∃ δ > 0,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ → ∀ x : ℝ, |g j x t - g j x t₀| < ε) :
    ContTimeL2 dom 1 (fun x t => ∑' j, g j x t) := by
  let w : ℝ → ℝ → ℝ := fun x t => ∑' j, g j x t
  have hw_cont : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (fun x => w x t) := fun t ht =>
    continuous_tsum_of_bound (fun j => hcont_x j t ht) hM (fun j x => hbd j x t ht)
  have hw_L2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, InL2 dom (fun x => w x t) := fun t ht => by
    have : IsFiniteMeasure (volume.restrict dom) := finiteMeasure_dom
    exact MemLp.of_bound (hw_cont t ht).aestronglyMeasurable (∑' j, M j)
      (Eventually.of_forall fun x => by
        have hsn : Summable (fun j => ‖g j x t‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun j => by simpa only [Real.norm_eq_abs] using hbd j x t ht) hM
        exact (norm_tsum_le_tsum_norm hsn).trans
          (hsn.tsum_le_tsum (fun j => by rw [Real.norm_eq_abs]; exact hbd j x t ht) hM))
  refine ⟨hw_L2, fun t₀ ht₀ => ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let η : ℝ := Real.sqrt (ε / (4 * Real.pi))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have htail : Tendsto (fun N : ℕ => ∑' j, M (j + N)) atTop (nhds 0) := by
    have h2 : ∀ N : ℕ, ∑' j, M (j + N) = (∑' j, M j) - ∑ j ∈ Finset.range N, M j :=
      fun N => eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (hM.sum_add_tsum_nat_add N))
    have h0 := (tendsto_const_nhds (x := ∑' j, M j)).sub hM.hasSum.tendsto_sum_nat
    rw [sub_self] at h0; exact h0.congr fun N => (h2 N).symm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail (η / 4) (by linarith)
  have hMN : ∑' j, M (j + N) < η / 4 := by
    have h := hN N le_rfl
    have hnn : 0 ≤ ∑' j, M (j + N) :=
      tsum_nonneg fun j => (abs_nonneg _).trans (hbd (j + N) 0 t₀ ht₀)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
  have hfin : ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ →
      ∀ x : ℝ, |(∑ j ∈ Finset.range N, g j x t) - ∑ j ∈ Finset.range N, g j x t₀| < η / 2 := by
    cases N with
    | zero => exact ⟨1, one_pos, fun _ _ _ _ => by simp [hη]⟩
    | succ n =>
      have hall : ∀ j : ℕ, ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |t - t₀| < δ → ∀ x : ℝ, |g j x t - g j x t₀| < η / (2 * ((n : ℝ) + 1)) :=
        fun j => hunif_t j t₀ ht₀ _ (by positivity)
      choose δf hδf hcl using hall
      let s := Finset.range (n + 1)
      have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
      refine ⟨s.inf' hs δf, (Finset.lt_inf'_iff hs).mpr fun j _ => hδf j,
        fun t ht htd x => ?_⟩
      rw [← Finset.sum_sub_distrib]
      calc |∑ j ∈ s, (g j x t - g j x t₀)|
          ≤ ∑ j ∈ s, |g j x t - g j x t₀| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _j ∈ s, η / (2 * ((n : ℝ) + 1)) :=
            Finset.sum_lt_sum_of_nonempty hs fun j hj =>
              hcl j t ht (lt_of_lt_of_le htd (Finset.inf'_le δf hj)) x
        _ = η / 2 := by
            simp only [s, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
              Nat.cast_one]
            have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hne]
  obtain ⟨δ, hδ, hδ_cl⟩ := hfin
  refine ⟨δ, hδ, fun t ht htd => ?_⟩
  rw [Real.dist_eq] at htd
  have hpt : ∀ x : ℝ, |w x t - w x t₀| ≤ η := fun x => by
    have hs1 : Summable (fun j => g j x t) :=
      Summable.of_norm_bounded hM fun j => by simpa only [Real.norm_eq_abs] using hbd j x t ht
    have hs2 : Summable (fun j => g j x t₀) :=
      Summable.of_norm_bounded hM fun j => by simpa only [Real.norm_eq_abs] using hbd j x t₀ ht₀
    have hMN_s : Summable (fun j => M (j + N)) := hM.comp_injective (add_left_injective N)
    have hsn1 := (hs1.comp_injective (add_left_injective N)).norm
    have ht1 : |∑' j, g (j + N) x t| ≤ ∑' j, M (j + N) := by
      rw [← Real.norm_eq_abs]; exact (norm_tsum_le_tsum_norm hsn1).trans
        (hsn1.tsum_le_tsum (fun j => by rw [Real.norm_eq_abs]; exact hbd (j + N) x t ht) hMN_s)
    have hsn2 := (hs2.comp_injective (add_left_injective N)).norm
    have ht2 : |∑' j, g (j + N) x t₀| ≤ ∑' j, M (j + N) := by
      rw [← Real.norm_eq_abs]; exact (norm_tsum_le_tsum_norm hsn2).trans
        (hsn2.tsum_le_tsum (fun j => by rw [Real.norm_eq_abs]; exact hbd (j + N) x t₀ ht₀) hMN_s)
    have hdec : w x t - w x t₀ =
        ((∑ j ∈ Finset.range N, g j x t) - ∑ j ∈ Finset.range N, g j x t₀) +
        (∑' j, g (j + N) x t) - (∑' j, g (j + N) x t₀) := by
      dsimp only [w]
      rw [← Summable.sum_add_tsum_nat_add N hs1, ← Summable.sum_add_tsum_nat_add N hs2]; ring
    rw [hdec]
    have hf0 := hδ_cl t ht htd x
    have ha := abs_sub (((∑ j ∈ Finset.range N, g j x t) - ∑ j ∈ Finset.range N, g j x t₀) +
      ∑' j, g (j + N) x t) (∑' j, g (j + N) x t₀)
    have hb := abs_add_le ((∑ j ∈ Finset.range N, g j x t) - ∑ j ∈ Finset.range N, g j x t₀)
      (∑' j, g (j + N) x t)
    linarith
  have : IsFiniteMeasure (volume.restrict dom) := finiteMeasure_dom
  have hnn : 0 ≤ ∫ x in dom, (w x t - w x t₀) ^ 2 :=
    setIntegral_nonneg isOpen_Ioo.measurableSet fun _ _ => sq_nonneg _
  have hint : IntegrableOn (fun x => (w x t - w x t₀) ^ 2) dom volume :=
    Integrable.of_bound (((hw_cont t ht).sub (hw_cont t₀ ht₀)).pow 2).aestronglyMeasurable
      (η ^ 2) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpt x) 2)
  have hle : (∫ x in dom, (w x t - w x t₀) ^ 2) ≤ ε / 2 := by
    calc (∫ x in dom, (w x t - w x t₀) ^ 2)
        ≤ ∫ _ in dom, η ^ 2 :=
          setIntegral_mono hint (integrable_const _) fun x => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt x) 2
      _ = (2 * Real.pi) * η ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, volume_dom_toReal]
      _ = ε / 2 := by
          dsimp only [η]; rw [Real.sq_sqrt (by positivity)]
          field_simp [Real.pi_pos.ne']; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- Orthogonality of `cos(m x)` and `sin(m x)` on `(0, 2π)` for positive integers `m, n`. -/
lemma integral_cos_mul_cos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∫ x in dom, Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x)) =
      if m = n then Real.pi else 0 := by
  have hprim : ∀ k : ℕ, 0 < k → (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * x)) = 0 :=
    fun k hk => by
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hd : ∀ x ∈ Set.uIcc 0 (2 * Real.pi),
          HasDerivAt (fun y => Real.sin ((k : ℝ) * y) / (k : ℝ)) (Real.cos ((k : ℝ) * x)) x :=
        fun x _ => by
          have h1 : HasDerivAt (fun y => (k : ℝ) * y) (k : ℝ) x := by
            simpa using (hasDerivAt_id x).const_mul (k : ℝ)
          refine (h1.sin.div_const (k : ℝ)).congr_deriv ?_
          field_simp [hk0]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x => Real.cos ((k : ℝ) * x)).intervalIntegrable _ _)]
      have hs : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
        rw [show (k : ℝ) * (2 * Real.pi) = 0 + (k : ℤ) * (2 * Real.pi) by push_cast; ring,
            Real.sin_add_int_mul_two_pi, Real.sin_zero]
      simp [hs]
  have hid : ∀ x : ℝ, Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) =
      (Real.cos (((m : ℝ) - (n : ℝ)) * x) + Real.cos (((m : ℝ) + (n : ℝ)) * x)) / 2 := fun x => by
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  rw [dom, interval_eq_Ioo two_pi_pos.le]
  simp_rw [hid, intervalIntegral.integral_div]
  have hi1 : IntervalIntegrable (fun x => Real.cos (((m : ℝ) - (n : ℝ)) * x)) volume
      0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => Real.cos (((m : ℝ) + (n : ℝ)) * x)) volume
      0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2]
  have hplus : (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (((m : ℝ) + (n : ℝ)) * x)) = 0 := by
    simpa only [Nat.cast_add] using hprim (m + n) (Nat.add_pos_left hm n)
  rw [hplus, add_zero]
  split_ifs with heq
  · subst heq; simp
  · have hminus : (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (((m : ℝ) - (n : ℝ)) * x)) = 0 := by
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hcast : ∀ x : ℝ, Real.cos (((m : ℝ) - (n : ℝ)) * x) =
            Real.cos (((n - m : ℕ) : ℝ) * x) := fun x => by
          rw [Nat.cast_sub hlt.le, ← Real.cos_neg]; congr 1; ring
        simp_rw [hcast]; exact hprim (n - m) (Nat.sub_pos_of_lt hlt)
      · have hcast : ∀ x : ℝ, Real.cos (((m : ℝ) - (n : ℝ)) * x) =
            Real.cos (((m - n : ℕ) : ℝ) * x) := fun x => by rw [Nat.cast_sub hgt.le]
        simp_rw [hcast]; exact hprim (m - n) (Nat.sub_pos_of_lt hgt)
    rw [hminus, zero_div]

lemma integral_sin_mul_sin {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∫ x in dom, Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x)) =
      if m = n then Real.pi else 0 := by
  have hid : ∀ x : ℝ, Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x) =
      Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) -
      Real.cos (((m : ℝ) + (n : ℝ)) * x) := fun x => by
    rw [add_mul, Real.cos_add]; ring
  have hplus : (∫ x in dom, Real.cos (((m : ℝ) + (n : ℝ)) * x)) = 0 := by
    have hk : 0 < m + n := Nat.add_pos_left hm n
    have hne : (m : ℝ) + (n : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [dom, interval_eq_Ioo two_pi_pos.le]
    have hd : ∀ x ∈ Set.uIcc 0 (2 * Real.pi),
        HasDerivAt (fun y => Real.sin (((m : ℝ) + (n : ℝ)) * y) / ((m : ℝ) + (n : ℝ)))
          (Real.cos (((m : ℝ) + (n : ℝ)) * x)) x := fun x _ => by
      have h1 : HasDerivAt (fun y => ((m : ℝ) + (n : ℝ)) * y) ((m : ℝ) + (n : ℝ)) x := by
        simpa using (hasDerivAt_id x).const_mul _
      exact (h1.sin.div_const _).congr_deriv (by field_simp [hne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hs : Real.sin (((m : ℝ) + (n : ℝ)) * (2 * Real.pi)) = 0 := by
      rw [show ((m : ℝ) + (n : ℝ)) * (2 * Real.pi) =
            0 + ((m + n : ℕ) : ℤ) * (2 * Real.pi) by push_cast; ring,
          Real.sin_add_int_mul_two_pi, Real.sin_zero]
    simp [hs]
  have : IsFiniteMeasure (volume.restrict dom) := finiteMeasure_dom
  have hi1 : IntegrableOn (fun x => Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x)) dom volume :=
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _))
  have hi2 : IntegrableOn (fun x => Real.cos (((m : ℝ) + (n : ℝ)) * x)) dom volume :=
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  simp_rw [hid]
  rw [integral_sub hi1 hi2, hplus, sub_zero, integral_cos_mul_cos hm hn]

lemma freq_eq_nat (j : ℕ) : freq j = ((4 ^ (j + 1) : ℕ) : ℝ) := by unfold freq; push_cast; rfl

lemma freq_nat_inj {i j : ℕ} (h : 4 ^ (i + 1) = 4 ^ (j + 1)) : i = j :=
  Nat.succ.inj (Nat.pow_right_injective (by norm_num : 2 ≤ 4) h)

lemma integral_sq_cos_sum (c : ℕ → ℝ) (N : ℕ) :
    (∫ x in dom, (∑ j ∈ Finset.range N, c j * Real.cos (freq j * x)) ^ 2) =
      Real.pi * ∑ j ∈ Finset.range N, (c j) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict dom) := finiteMeasure_dom
  induction N with
  | zero => simp
  | succ n ih =>
    let S : ℝ → ℝ := fun x => ∑ j ∈ Finset.range n, c j * Real.cos (freq j * x)
    let T : ℝ → ℝ := fun x => c n * Real.cos (freq n * x)
    have hbd : ∀ g : ℝ → ℝ, Continuous g → (∃ B, ∀ x, |g x| ≤ B) → IntegrableOn g dom volume :=
      fun g hg ⟨B, hB⟩ => Integrable.of_bound hg.aestronglyMeasurable B
        (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hB x)
    have hSc : Continuous S := continuous_finsetSum _ fun j _ => by fun_prop
    have hTc : Continuous T := by fun_prop
    have hSB : ∀ x, |S x| ≤ ∑ j ∈ Finset.range n, |c j| := fun x =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    have hTB : ∀ x, |T x| ≤ |c n| := fun x => by
      dsimp only [T]; rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    let BS := ∑ j ∈ Finset.range n, |c j|
    have hiS2 := hbd (fun x => (S x) ^ 2) (hSc.pow 2) ⟨BS ^ 2, fun x => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hSB x) 2⟩
    have hiST := hbd (fun x => 2 * S x * T x) ((continuous_const.mul hSc).mul hTc)
      ⟨2 * BS * |c n|, fun x => by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hSB x) two_pos.le) (hTB x)
          (abs_nonneg _) (mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _))⟩
    have hiT2 := hbd (fun x => (T x) ^ 2) (hTc.pow 2) ⟨|c n| ^ 2, fun x => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hTB x) 2⟩
    have hexp : ∀ x, (∑ j ∈ Finset.range (n + 1), c j * Real.cos (freq j * x)) ^ 2 =
        ((S x) ^ 2 + 2 * S x * T x) + (T x) ^ 2 := fun x => by
      rw [Finset.sum_range_succ]; dsimp only [S, T]; ring
    simp_rw [hexp]
    have hadd1 : (∫ x in dom, ((S x) ^ 2 + 2 * S x * T x) + (T x) ^ 2) =
        (∫ x in dom, (S x) ^ 2 + 2 * S x * T x) + ∫ x in dom, (T x) ^ 2 :=
      integral_add (hiS2.add hiST) hiT2
    have hadd2 : (∫ x in dom, (S x) ^ 2 + 2 * S x * T x) =
        (∫ x in dom, (S x) ^ 2) + ∫ x in dom, 2 * S x * T x :=
      integral_add hiS2 hiST
    rw [hadd1, hadd2, ih]
    have hcross : (∫ x in dom, 2 * S x * T x) = 0 := by
      have hfn : (fun x => 2 * S x * T x) = fun x =>
          ∑ j ∈ Finset.range n, (2 * c j * c n) *
            (Real.cos (freq j * x) * Real.cos (freq n * x)) := by
        ext x; dsimp only [S, T]; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hfn, integral_finsetSum _ fun j _ =>
        hbd _ (by fun_prop) ⟨|2 * c j * c n|, fun x => by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (by
              rw [abs_mul]
              exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _))⟩]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [integral_const_mul, freq_eq_nat j, freq_eq_nat n,
          integral_cos_mul_cos (by positivity) (by positivity),
          if_neg (fun h => (Finset.mem_range.mp hj).ne (freq_nat_inj h)), mul_zero]
    have hdiag : (∫ x in dom, (T x) ^ 2) = Real.pi * (c n) ^ 2 := by
      have : (fun x => (T x) ^ 2) =
          fun x => (c n) ^ 2 * (Real.cos (freq n * x) * Real.cos (freq n * x)) := by
        ext x; dsimp only [T]; ring
      rw [this, integral_const_mul, freq_eq_nat n,
          integral_cos_mul_cos (by positivity) (by positivity), if_pos rfl, mul_comm]
    rw [hcross, hdiag, Finset.sum_range_succ]; ring

/-! ### Section 3: Explicit counterexample `u, a₁, …, a₅` and verification of all hypotheses -/

def a1 (_ _ : ℝ) : ℝ := 1
def a0 (_ _ : ℝ) : ℝ := 0

def a5 (x t : ℝ) : ℝ := ∑' j : ℕ, amp j * pulse j t * Real.sin (freq j * x)
def da5 (x t : ℝ) : ℝ := ∑' j : ℕ, amp j * pulse j t * freq j * Real.cos (freq j * x)

def uF (x t : ℝ) : ℝ := ∑' j : ℕ, mode j t * Real.sin (freq j * x)
def uxF (x t : ℝ) : ℝ := ∑' j : ℕ, mode j t * freq j * Real.cos (freq j * x)
def uxxF (x t : ℝ) : ℝ := ∑' j : ℕ, -(mode j t * (freq j) ^ 2 * Real.sin (freq j * x))
def uxxxF (x t : ℝ) : ℝ := ∑' j : ℕ, -(mode j t * (freq j) ^ 3 * Real.cos (freq j * x))
def utF (x t : ℝ) : ℝ := uxxF x t + a5 x t

lemma contTimeH1_const (c : ℝ) : ContTimeH1 dom 1 (fun _ _ => c) := by
  have hp : IsH1Pair dom (fun _ => c) (fun _ => 0) :=
    isH1Pair_of_hasDerivAt continuous_const continuous_const (fun x => hasDerivAt_const x c)
  have hp0 : IsH1Pair dom (fun _ => (0 : ℝ)) (fun _ => 0) :=
    isH1Pair_of_hasDerivAt continuous_const continuous_const (fun x => hasDerivAt_const x 0)
  exact ⟨fun _ _ => 0, fun _ _ => hp,
    ⟨fun _ _ => hp.1, fun _ _ => by simpa using tendsto_const_nhds⟩,
    ⟨fun _ _ => hp0.1, fun _ _ => by simpa using tendsto_const_nhds⟩⟩

lemma a5_eq_single_or_zero (t : ℝ) :
    (∀ j, pulse j t = 0) ∨ ∃ j₀, ∀ j ≠ j₀, pulse j t = 0 := by
  by_cases h : ∃ j₀, pulse j₀ t ≠ 0
  · obtain ⟨j₀, hj₀⟩ := h
    exact Or.inr ⟨j₀, fun j hj => (pulse_disjoint hj t).resolve_right hj₀⟩
  · push Not at h; exact Or.inl h

lemma contTimeH1_a5 : ContTimeH1 dom 1 a5 := by
  have hpair : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsH1Pair dom (fun x => a5 x t) (fun x => da5 x t) := by
    intro t _
    rcases a5_eq_single_or_zero t with hall | ⟨j₀, hj₀⟩
    · have h1 : (fun x => a5 x t) = fun _ => 0 := by ext x; simp [a5, hall]
      have h2 : (fun x => da5 x t) = fun _ => 0 := by ext x; simp [da5, hall]
      rw [h1, h2]
      exact isH1Pair_of_hasDerivAt continuous_const continuous_const fun x => hasDerivAt_const x 0
    · have h1 : (fun x => a5 x t) = fun x => amp j₀ * pulse j₀ t * Real.sin (freq j₀ * x) := by
        ext x; exact tsum_eq_single j₀ fun j hj => by simp [hj₀ j hj]
      have h2 : (fun x => da5 x t) =
          fun x => amp j₀ * pulse j₀ t * freq j₀ * Real.cos (freq j₀ * x) := by
        ext x; exact tsum_eq_single j₀ fun j hj => by simp [hj₀ j hj]
      rw [h1, h2]
      refine isH1Pair_of_hasDerivAt (by fun_prop) (by fun_prop) fun x => ?_
      have hd : HasDerivAt (fun y => freq j₀ * y) (freq j₀) x := by
        simpa using (hasDerivAt_id x).const_mul (freq j₀)
      exact (hd.sin.const_mul (amp j₀ * pulse j₀ t)).congr_deriv (by ring)
  have hct : ∀ (v : ℝ → ℝ → ℝ) (c : ℕ → ℝ) (trig : ℕ → ℝ → ℝ),
      (∀ x t, v x t = ∑' j, c j * pulse j t * trig j x) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, InL2 dom (fun x => v x t)) →
      (∀ j, (c j) ^ 2 ≤ 1 / ((j : ℝ) + 1)) →
      (∀ j x, |trig j x| ≤ 1) →
      (∀ j, Continuous (trig j)) →
      ContTimeL2 dom 1 v := by
    intro v c trig hv hL2 hc htr htrc
    have : IsFiniteMeasure (volume.restrict dom) := finiteMeasure_dom
    refine ⟨hL2, fun t₀ _ => ?_⟩
    by_cases hhalf : t₀ = 1 / 2
    · subst hhalf
      have hv0 : ∀ x, v x (1 / 2) = 0 := fun x => by
        rw [hv]; have hz : ∀ j, c j * pulse j (1 / 2) * trig j x = 0 := fun j => by
          rw [pulse_eq_zero_of_ge (tR_lt_half j).le, mul_zero, zero_mul]
        simp only [hz, tsum_zero]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      let N : ℕ := Nat.ceil (4 * Real.pi / ε)
      refine ⟨1 / lam N, one_div_pos.mpr (lam_pos N), fun t _ htd => ?_⟩
      rw [Real.dist_eq] at htd
      have hbd_pt : ∀ x, (v x t - v x (1 / 2)) ^ 2 ≤ 1 / ((N : ℝ) + 1) := fun x => by
        rw [hv0 x, sub_zero, hv]
        rcases a5_eq_single_or_zero t with hall | ⟨j₀, hj₀⟩
        · simp [hall]; positivity
        · rw [tsum_eq_single j₀ fun j hj => by rw [hj₀ j hj, mul_zero, zero_mul]]
          by_cases hp0 : pulse j₀ t = 0
          · rw [hp0, mul_zero, zero_mul, sq, mul_zero]; positivity
          · have htR : t < tR j₀ := by
              by_contra h; exact hp0 (pulse_eq_zero_of_ge (not_lt.mp h))
            have hlam_lt : lam N < lam j₀ := by
              have h2 : 1 / 2 - t < 1 / lam N := by linarith [(abs_lt.mp htd).1]
              have h3 : 1 / lam j₀ < 1 / 2 - t := by unfold tR at htR; linarith
              exact (one_div_lt_one_div (lam_pos j₀) (lam_pos N)).mp (h3.trans h2)
            have hNj : N ≤ j₀ := by
              by_contra h; push Not at h
              have : lam j₀ ≤ lam N :=
                pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ h.le)
              linarith
            have hmul : |c j₀ * pulse j₀ t * trig j₀ x| ≤ |c j₀| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (pulse_nonneg j₀ t)]
              calc |c j₀| * pulse j₀ t * |trig j₀ x|
                  ≤ |c j₀| * 1 * 1 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (pulse_le_one j₀ t) (abs_nonneg _))
                      (htr j₀ x) (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
                _ = |c j₀| := by ring
            calc (c j₀ * pulse j₀ t * trig j₀ x) ^ 2
                = |c j₀ * pulse j₀ t * trig j₀ x| ^ 2 := (sq_abs _).symm
              _ ≤ |c j₀| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmul 2
              _ = (c j₀) ^ 2 := sq_abs _
              _ ≤ 1 / ((j₀ : ℝ) + 1) := hc j₀
              _ ≤ 1 / ((N : ℝ) + 1) :=
                  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hNj)
      have hvc : Continuous (fun x => (v x t - v x (1 / 2)) ^ 2) := by
        rcases a5_eq_single_or_zero t with hall | ⟨j₀, hj₀⟩
        · have : (fun x => (v x t - v x (1 / 2)) ^ 2) = fun _ => 0 := by
            ext x; rw [hv0, sub_zero, hv]; simp [hall]
          rw [this]; exact continuous_const
        · have : (fun x => (v x t - v x (1 / 2)) ^ 2) =
              fun x => (c j₀ * pulse j₀ t * trig j₀ x) ^ 2 := by
            ext x; rw [hv0, sub_zero, hv, tsum_eq_single j₀ fun j hj => by simp [hj₀ j hj]]
          rw [this]; exact (continuous_const.mul (htrc j₀)).pow 2
      have hint : IntegrableOn (fun x => (v x t - v x (1 / 2)) ^ 2) dom volume :=
        Integrable.of_bound hvc.aestronglyMeasurable (1 / ((N : ℝ) + 1))
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbd_pt x)
      have hnn : 0 ≤ ∫ x in dom, (v x t - v x (1 / 2)) ^ 2 :=
        setIntegral_nonneg isOpen_Ioo.measurableSet fun _ _ => sq_nonneg _
      have hle : (∫ x in dom, (v x t - v x (1 / 2)) ^ 2) ≤ (2 * Real.pi) / ((N : ℝ) + 1) := by
        calc (∫ x in dom, (v x t - v x (1 / 2)) ^ 2)
            ≤ ∫ _ in dom, 1 / ((N : ℝ) + 1) :=
              setIntegral_mono hint (integrable_const _) hbd_pt
          _ = (2 * Real.pi) / ((N : ℝ) + 1) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, volume_dom_toReal]; ring
      have hlt : (2 * Real.pi) / ((N : ℝ) + 1) < ε := by
        have hNc : 4 * Real.pi / ε ≤ (N : ℝ) := Nat.le_ceil _
        have hNp : 4 * Real.pi / ε < (N : ℝ) + 1 := by linarith
        rw [div_lt_iff₀ (by positivity)]
        have := mul_lt_mul_of_pos_right hNp hε
        rw [div_mul_cancel₀ _ hε.ne'] at this
        linarith [Real.pi_pos]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      exact hle.trans_lt hlt
    · let δ₀ : ℝ := |t₀ - 1 / 2| / 2
      have hδ₀ : 0 < δ₀ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hhalf))
      let M : ℕ := Nat.ceil (2 / δ₀)
      have hfin_eq : ∀ t : ℝ, |t - t₀| < δ₀ → ∀ x : ℝ,
          v x t = ∑ j ∈ Finset.range M, c j * pulse j t * trig j x := by
        intro t htd x
        rw [hv]
        refine tsum_eq_sum fun j hj => ?_
        rw [Finset.mem_range, not_lt] at hj
        have hdist : δ₀ < |t - 1 / 2| := by
          have h1 : |t₀ - 1 / 2| = 2 * δ₀ := by dsimp only [δ₀]; ring
          have h2 := abs_sub_abs_le_abs_sub (t₀ - 1 / 2) (t₀ - t)
          have h3 : (t₀ - 1 / 2) - (t₀ - t) = t - 1 / 2 := by ring
          rw [h3, abs_sub_comm t₀ t] at h2; linarith
        have hlj : 2 / δ₀ ≤ lam j :=
          (Nat.le_ceil _).trans ((Nat.cast_le.mpr hj).trans (nat_le_sixteen_pow_succ j))
        have h2l : 2 / lam j ≤ δ₀ := by
          rw [div_le_iff₀ (lam_pos j)]
          have := mul_le_mul_of_nonneg_right hlj hδ₀.le
          rw [div_mul_cancel₀ _ hδ₀.ne'] at this; linarith
        have hp0 : pulse j t = 0 := by
          rcases lt_or_ge t (1 / 2) with hlt | hge
          · rw [abs_of_neg (by linarith)] at hdist
            exact pulse_eq_zero_of_le (by unfold tL; linarith)
          · exact pulse_eq_zero_of_ge ((tR_lt_half j).le.trans hge)
        rw [hp0, mul_zero, zero_mul]
      have hcont_sum : Continuous (fun t =>
          ∑ j ∈ Finset.range M, |c j| * |pulse j t - pulse j t₀|) :=
        continuous_finsetSum _ fun j _ =>
          continuous_const.mul (((continuous_pulse j).sub continuous_const).abs)
      have h0_sum : (∑ j ∈ Finset.range M, |c j| * |pulse j t₀ - pulse j t₀|) = 0 := by simp
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      let η : ℝ := Real.sqrt (ε / (4 * Real.pi))
      have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
      obtain ⟨δ₁, hδ₁, hδ₁_cl⟩ := Metric.continuousAt_iff.mp hcont_sum.continuousAt η hη
      refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun t _ htd => ?_⟩
      rw [Real.dist_eq] at htd
      have hS : (∑ j ∈ Finset.range M, |c j| * |pulse j t - pulse j t₀|) < η := by
        have h := hδ₁_cl (show dist t t₀ < δ₁ by
          rw [Real.dist_eq]; exact htd.trans_le (min_le_right _ _))
        rwa [h0_sum, Real.dist_eq, sub_zero,
            abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)] at h
      have htd0 : |t - t₀| < δ₀ := htd.trans_le (min_le_left _ _)
      have ht00 : |t₀ - t₀| < δ₀ := by simp [hδ₀]
      have hpt : ∀ x, |v x t - v x t₀| ≤ η := fun x => by
        rw [hfin_eq t htd0 x, hfin_eq t₀ ht00 x, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans hS.le)
        rw [show c j * pulse j t * trig j x - c j * pulse j t₀ * trig j x =
              c j * (pulse j t - pulse j t₀) * trig j x by ring, abs_mul, abs_mul]
        exact mul_le_of_le_one_right (by positivity) (htr j x)
      have hvc : Continuous (fun x => (v x t - v x t₀) ^ 2) := by
        have : (fun x => (v x t - v x t₀) ^ 2) = fun x =>
            ((∑ j ∈ Finset.range M, c j * pulse j t * trig j x) -
              ∑ j ∈ Finset.range M, c j * pulse j t₀ * trig j x) ^ 2 := by
          ext x; rw [hfin_eq t htd0 x, hfin_eq t₀ ht00 x]
        rw [this]
        exact ((continuous_finsetSum _ fun j _ => continuous_const.mul (htrc j)).sub
          (continuous_finsetSum _ fun j _ => continuous_const.mul (htrc j))).pow 2
      have hint : IntegrableOn (fun x => (v x t - v x t₀) ^ 2) dom volume :=
        Integrable.of_bound hvc.aestronglyMeasurable (η ^ 2)
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hpt x) 2)
      have hnn : 0 ≤ ∫ x in dom, (v x t - v x t₀) ^ 2 :=
        setIntegral_nonneg isOpen_Ioo.measurableSet fun _ _ => sq_nonneg _
      have hle : (∫ x in dom, (v x t - v x t₀) ^ 2) ≤ ε / 2 := by
        calc (∫ x in dom, (v x t - v x t₀) ^ 2)
            ≤ ∫ _ in dom, η ^ 2 := setIntegral_mono hint (integrable_const _) fun x => by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt x) 2
          _ = (2 * Real.pi) * η ^ 2 := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, volume_dom_toReal]
          _ = ε / 2 := by
              dsimp only [η]; rw [Real.sq_sqrt (by positivity)]
              field_simp [Real.pi_pos.ne']; ring
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith
  refine ⟨da5, hpair, ?_, ?_⟩
  · refine hct a5 amp (fun j x => Real.sin (freq j * x)) (fun _ _ => rfl)
      (fun t ht => (hpair t ht).1) (fun j => ?_) (fun _ _ => Real.abs_sin_le_one _)
      (fun j => by fun_prop)
    unfold amp
    have hf1 : (1 : ℝ) ≤ (freq j) ^ 2 := by
      have : (4 : ℝ) ≤ freq j := by
        unfold freq
        calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
          _ ≤ (4 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos j)
      nlinarith
    rw [one_div, inv_pow, mul_pow, Real.sq_sqrt (by positivity), ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) hf1)
  · refine hct da5 (fun j => amp j * freq j) (fun j x => Real.cos (freq j * x))
      (fun x t => by unfold da5; exact tsum_congr fun j => by ring) (fun t ht => (hpair t ht).2.1) (fun j => ?_)
      (fun _ _ => Real.abs_cos_le_one _) (fun j => by fun_prop)
    have : amp j * freq j = 1 / Real.sqrt ((j : ℝ) + 1) := by
      unfold amp; field_simp [(freq_pos j).ne']
    rw [this, div_pow, one_pow, Real.sq_sqrt (by positivity)]

lemma h2Triple_uF {t : ℝ} (h0 : 0 ≤ t) :
    IsH2Triple dom (fun x => uF x t) (fun x => uxF x t) (fun x => uxxF x t) := by
  have hs64 := summable_pow_succ (r := 1 / 64) (by norm_num) (by norm_num)
  have hs16 := summable_pow_succ (r := 1 / 16) (by norm_num) (by norm_num)
  have hs4 := summable_pow_succ (r := 1 / 4) (by norm_num) (by norm_num)
  have hb0 : ∀ j x, |mode j t * Real.sin (freq j * x)| ≤ (1 / 64 : ℝ) ^ (j + 1) := fun j x => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
      (mode_mul_pow_le j h0).1
  have hb1 : ∀ j x, |mode j t * freq j * Real.cos (freq j * x)| ≤ (1 / 16 : ℝ) ^ (j + 1) :=
    fun j x => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (mode_mul_pow_le j h0).2.1
  have hb2 : ∀ j x, |-(mode j t * (freq j) ^ 2 * Real.sin (freq j * x))| ≤
      (1 / 4 : ℝ) ^ (j + 1) := fun j x => by
    rw [abs_neg, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
      (mode_mul_pow_le j h0).2.2
  have hc0 : Continuous (fun x => uF x t) :=
    continuous_tsum_of_bound (fun j => by fun_prop) hs64 hb0
  have hc1 : Continuous (fun x => uxF x t) :=
    continuous_tsum_of_bound (fun j => by fun_prop) hs16 hb1
  have hc2 : Continuous (fun x => uxxF x t) :=
    continuous_tsum_of_bound (fun j => by fun_prop) hs4 hb2
  have hd0 : ∀ x, HasDerivAt (fun y => uF y t) (uxF x t) x := fun x =>
    hasDerivAt_tsum_of_bound hs64 hs16 hb0 hb1 (fun j y => by
      have h1 : HasDerivAt (fun z => freq j * z) (freq j) y := by
        simpa using (hasDerivAt_id y).const_mul (freq j)
      exact (h1.sin.const_mul (mode j t)).congr_deriv (by ring)) x
  have hd1 : ∀ x, HasDerivAt (fun y => uxF y t) (uxxF x t) x := fun x =>
    hasDerivAt_tsum_of_bound hs16 hs4 hb1 hb2 (fun j y => by
      have h1 : HasDerivAt (fun z => freq j * z) (freq j) y := by
        simpa using (hasDerivAt_id y).const_mul (freq j)
      exact (h1.cos.const_mul (mode j t * freq j)).congr_deriv (by ring)) x
  exact ⟨isH1Pair_of_hasDerivAt hc0 hc1 hd0, isH1Pair_of_hasDerivAt hc1 hc2 hd1⟩

lemma contTimeH2_uF : ContTimeH2With dom 1 uF uxF uxxF := by
  have hunif : ∀ (a : ℕ → ℝ → ℝ) (trig : ℕ → ℝ → ℝ),
      (∀ j, Continuous (a j)) → (∀ j x, |trig j x| ≤ 1) →
      ∀ j, ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, ∀ ε > 0, ∃ δ > 0,
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ →
          ∀ x : ℝ, |a j t * trig j x - a j t₀ * trig j x| < ε := by
    intro a trig hac htr j t₀ _ ε hε
    obtain ⟨δ, hδ, hcl⟩ := Metric.continuousAt_iff.mp (hac j).continuousAt ε hε
    refine ⟨δ, hδ, fun t _ htd x => ?_⟩
    rw [← sub_mul, abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (htr j x))
      (by simpa only [Real.dist_eq] using hcl (by rwa [Real.dist_eq]))
  refine ⟨fun t ht => h2Triple_uF ht.1, ?_, ?_, ?_⟩
  · exact contTimeL2_of_tsum (M := fun j => (1 / 64 : ℝ) ^ (j + 1))
      (summable_pow_succ (by norm_num) (by norm_num))
      (fun j x t ht => by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
          (mode_mul_pow_le j ht.1).1)
      (fun j _ _ => by fun_prop)
      (hunif mode (fun j x => Real.sin (freq j * x)) continuous_mode
        (fun _ _ => Real.abs_sin_le_one _))
  · exact contTimeL2_of_tsum (M := fun j => (1 / 16 : ℝ) ^ (j + 1))
      (summable_pow_succ (by norm_num) (by norm_num))
      (fun j x t ht => by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
          (mode_mul_pow_le j ht.1).2.1)
      (fun j _ _ => by fun_prop)
      (hunif (fun j t => mode j t * freq j) (fun j x => Real.cos (freq j * x))
        (fun j => (continuous_mode j).mul continuous_const)
        (fun _ _ => Real.abs_cos_le_one _))
  · have h := contTimeL2_of_tsum (M := fun j => (1 / 4 : ℝ) ^ (j + 1))
      (g := fun j x t => (-(mode j t * (freq j) ^ 2)) * Real.sin (freq j * x))
      (summable_pow_succ (by norm_num) (by norm_num))
      (fun j x t ht => by
        rw [abs_mul, abs_neg]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
          (mode_mul_pow_le j ht.1).2.2)
      (fun j _ _ => by fun_prop)
      (hunif (fun j t => -(mode j t * (freq j) ^ 2)) (fun j x => Real.sin (freq j * x))
        (fun j => ((continuous_mode j).mul continuous_const).neg)
        (fun _ _ => Real.abs_sin_le_one _))
    have heq : (fun x t => ∑' j, -(mode j t * (freq j) ^ 2) * Real.sin (freq j * x)) = uxxF := by
      ext x t; unfold uxxF; simp only [neg_mul]
    rwa [heq] at h

lemma ae_ne_half :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), t ∈ Set.Ioo (0 : ℝ) 1 ∧ t ≠ 1 / 2 := by
  have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), t ∈ Set.Ioo (0 : ℝ) 1 :=
    ae_restrict_mem isOpen_Ioo.measurableSet
  have h2 : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), t ≠ (1 / 2 : ℝ) :=
    ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [h1, h2] with t ht1 ht2 using ⟨ht1, ht2⟩

lemma weaklyMeasurable_of_series (a : ℕ → ℝ → ℝ) (trig : ℕ → ℝ → ℝ)
    (hac : ∀ j, Continuous (a j)) (htrc : ∀ j, Continuous (trig j))
    (htr : ∀ j x, |trig j x| ≤ 1)
    (hsum : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ≠ 1 / 2 → Summable (fun j => |a j t|)) :
    WeaklyMeasurableL2 dom 1 (fun x t => ∑' j, a j t * trig j x) := by
  intro ψ hψ
  have hψ1 : IntegrableOn ψ dom volume := integrableOn_of_inL2 hψ
  let FN : ℕ → ℝ → ℝ := fun N t =>
    ∑ j ∈ Finset.range N, a j t * ∫ x in dom, trig j x * ψ x
  have hFN_meas : ∀ N, AEStronglyMeasurable (FN N) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    fun N => (continuous_finsetSum _ fun j _ => (hac j).mul continuous_const).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hFN_meas ?_
  filter_upwards [ae_ne_half] with t ⟨ht, hne⟩
  have hst := hsum t ht hne
  have hterm : ∀ j, IntegrableOn (fun x => (a j t * trig j x) * ψ x) dom volume := fun j =>
    (hψ1.norm.const_mul |a j t|).mono'
      (((htrc j).const_mul (a j t)).aestronglyMeasurable.mul hψ1.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (abs_nonneg _) (htr j x)) (abs_nonneg _))
  have hFN_eq : ∀ N, FN N t =
      ∫ x in dom, (∑ j ∈ Finset.range N, a j t * trig j x) * ψ x := fun N => by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun j _ => hterm j]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [mul_assoc]; rw [integral_const_mul]
  simp_rw [hFN_eq]
  refine tendsto_integral_of_dominated_convergence (fun x => (∑' j, |a j t|) * ‖ψ x‖)
    (fun N => (continuous_finsetSum _ fun j _ =>
      (htrc j).const_mul (a j t)).aestronglyMeasurable.mul hψ1.aestronglyMeasurable)
    (hψ1.norm.const_mul _)
    (fun N => Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc |∑ j ∈ Finset.range N, a j t * trig j x|
          ≤ ∑ j ∈ Finset.range N, |a j t| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
              rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (htr j x))
        _ ≤ ∑' j, |a j t| := hst.sum_le_tsum _ fun _ _ => abs_nonneg _)
    (Eventually.of_forall fun x => ?_)
  have hsx : Summable (fun j => a j t * trig j x) :=
    Summable.of_norm_bounded hst fun j => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (htr j x)
  exact hsx.hasSum.tendsto_sum_nat.mul_const (ψ x)

lemma inL2TimeH3_uF : InL2TimeH3 dom 1 uF := by
  have : IsFiniteMeasure (volume.restrict dom) := finiteMeasure_dom
  have hae_h3 : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      IsH3Quad dom (fun x => uF x t) (fun x => uxF x t)
        (fun x => uxxF x t) (fun x => uxxxF x t) := by
    filter_upwards [ae_ne_half] with t ⟨ht, hne⟩
    refine ⟨h2Triple_uF ht.1.le, ?_⟩
    have hs4 := summable_pow_succ (r := 1 / 4) (by norm_num) (by norm_num)
    have hs3 := summable_mode_cube_of_ne_half ht.1.le hne
    have hb2 : ∀ j x, |-(mode j t * (freq j) ^ 2 * Real.sin (freq j * x))| ≤
        (1 / 4 : ℝ) ^ (j + 1) := fun j x => by
      rw [abs_neg, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
        (mode_mul_pow_le j ht.1.le).2.2
    have hb3 : ∀ j x, |-(mode j t * (freq j) ^ 3 * Real.cos (freq j * x))| ≤
        mode j t * (freq j) ^ 3 := fun j x => by
      have hnn : 0 ≤ mode j t * (freq j) ^ 3 :=
        mul_nonneg (mode_nonneg ht.1.le) (pow_nonneg (freq_pos j).le 3)
      rw [abs_neg, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)
    exact isH1Pair_of_hasDerivAt
      (continuous_tsum_of_bound (fun j => by fun_prop) hs4 hb2)
      (continuous_tsum_of_bound (fun j => by fun_prop) hs3 hb3)
      (fun x => hasDerivAt_tsum_of_bound hs4 hs3 hb2 hb3 (fun j y => by
        have h1 : HasDerivAt (fun z => freq j * z) (freq j) y := by
          simpa using (hasDerivAt_id y).const_mul (freq j)
        exact ((h1.sin.const_mul (mode j t * (freq j) ^ 2)).neg).congr_deriv (by ring)) x)
  have hwm0 : WeaklyMeasurableL2 dom 1 uF :=
    weaklyMeasurable_of_series mode (fun j x => Real.sin (freq j * x)) continuous_mode
      (fun j => by fun_prop) (fun _ _ => Real.abs_sin_le_one _)
      (fun t ht _ => Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
        (fun j => (mode_mul_pow_le j ht.1.le).1) (summable_pow_succ (by norm_num) (by norm_num)))
  have hwm1 : WeaklyMeasurableL2 dom 1 uxF :=
    weaklyMeasurable_of_series (fun j t => mode j t * freq j) (fun j x => Real.cos (freq j * x))
      (fun j => (continuous_mode j).mul continuous_const)
      (fun j => by fun_prop) (fun _ _ => Real.abs_cos_le_one _)
      (fun t ht _ => Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
        (fun j => (mode_mul_pow_le j ht.1.le).2.1) (summable_pow_succ (by norm_num) (by norm_num)))
  have hwm2 : WeaklyMeasurableL2 dom 1 uxxF := by
    have h := weaklyMeasurable_of_series (fun j t => -(mode j t * (freq j) ^ 2))
      (fun j x => Real.sin (freq j * x))
      (fun j => ((continuous_mode j).mul continuous_const).neg)
      (fun j => by fun_prop) (fun _ _ => Real.abs_sin_le_one _)
      (fun t ht _ => Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
        (fun j => by rw [abs_neg]; exact (mode_mul_pow_le j ht.1.le).2.2)
        (summable_pow_succ (by norm_num) (by norm_num)))
    have heq : (fun x t => ∑' j, -(mode j t * (freq j) ^ 2) * Real.sin (freq j * x)) = uxxF := by
      ext x t; unfold uxxF; simp only [neg_mul]
    rwa [heq] at h
  have hwm3 : WeaklyMeasurableL2 dom 1 uxxxF := by
    have h := weaklyMeasurable_of_series (fun j t => -(mode j t * (freq j) ^ 3))
      (fun j x => Real.cos (freq j * x))
      (fun j => ((continuous_mode j).mul continuous_const).neg)
      (fun j => by fun_prop) (fun _ _ => Real.abs_cos_le_one _)
      (fun t ht hne => by
        refine (summable_mode_cube_of_ne_half ht.1.le hne).congr fun j => ?_
        rw [abs_neg, abs_of_nonneg (mul_nonneg (mode_nonneg ht.1.le)
          (pow_nonneg (freq_pos j).le 3))])
    have heq : (fun x t => ∑' j, -(mode j t * (freq j) ^ 3) * Real.cos (freq j * x)) = uxxxF := by
      ext x t; unfold uxxxF; simp only [neg_mul]
    rwa [heq] at h
  let M0 := ∑' j : ℕ, (1 / 64 : ℝ) ^ (j + 1)
  let M1 := ∑' j : ℕ, (1 / 16 : ℝ) ^ (j + 1)
  let M2 := ∑' j : ℕ, (1 / 4 : ℝ) ^ (j + 1)
  have hsub_int : IntegrableOn
      (fun t => (2 * Real.pi) * (M0 ^ 2 + M1 ^ 2 + M2 ^ 2) +
        Real.pi * ∑' j : ℕ, (mode j t * (freq j) ^ 3) ^ 2)
      (Set.Ioo (0 : ℝ) 1) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Ioo]⟩
    refine (integrable_const _).add (Integrable.const_mul ?_ Real.pi)
    have hterm_int : ∀ j : ℕ,
        IntegrableOn (fun t => (mode j t * (freq j) ^ 3) ^ 2) (Set.Ioo (0 : ℝ) 1) volume :=
      fun j => ((((continuous_mode j).mul continuous_const).pow 2).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hnorm_sum : Summable (fun j : ℕ =>
        ∫ t in Set.Ioo (0 : ℝ) 1, (mode j t * (freq j) ^ 3) ^ 2) :=
      Summable.of_nonneg_of_le
        (fun _ => setIntegral_nonneg isOpen_Ioo.measurableSet fun _ _ => sq_nonneg _)
        integral_mode_cube_sq_le
        ((summable_pow_succ (r := 1 / 16) (by norm_num) (by norm_num)).mul_left 2)
    have hsm : AEStronglyMeasurable
        (fun t => ∑' j : ℕ, (mode j t * (freq j) ^ 3) ^ 2)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun N => (continuous_finsetSum _ fun j _ =>
          (((continuous_mode j).mul continuous_const).pow 2)).aestronglyMeasurable)
        (by
          filter_upwards [ae_ne_half] with t ⟨ht, hne⟩
          have hsq : Summable (fun j => (mode j t * (freq j) ^ 3) ^ 2) :=
            Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
              nlinarith [mul_nonneg (mode_nonneg (j := j) ht.1.le) (pow_nonneg (freq_pos j).le 3),
                mode_freq_cube_le_one j ht.1.le]) (summable_mode_cube_of_ne_half ht.1.le hne)
          exact hsq.hasSum.tendsto_sum_nat)
    refine ⟨hsm, ?_⟩
    rw [HasFiniteIntegral]
    have hle_lint : (∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ‖∑' j : ℕ, (mode j t * (freq j) ^ 3) ^ 2‖ₑ) ≤
        ∑' j : ℕ, ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((mode j t * (freq j) ^ 3) ^ 2) := by
      have hm : ∀ j : ℕ, AEMeasurable
          (fun t => ENNReal.ofReal ((mode j t * (freq j) ^ 3) ^ 2))
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun j =>
        (((((continuous_mode j).mul continuous_const).pow 2).measurable).ennreal_ofReal).aemeasurable
      rw [← lintegral_tsum hm]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_ne_half] with t ⟨ht, hne⟩
      have hsq : Summable (fun j => (mode j t * (freq j) ^ 3) ^ 2) :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
          nlinarith [mul_nonneg (mode_nonneg (j := j) ht.1.le) (pow_nonneg (freq_pos j).le 3),
            mode_freq_cube_le_one j ht.1.le]) (summable_mode_cube_of_ne_half ht.1.le hne)
      rw [Real.enorm_eq_ofReal (tsum_nonneg fun _ => sq_nonneg _),
          ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsq]
    refine lt_of_le_of_lt hle_lint ?_
    have heq : ∀ j, (∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((mode j t * (freq j) ^ 3) ^ 2)) =
        ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1, (mode j t * (freq j) ^ 3) ^ 2) :=
      fun j => (ofReal_integral_eq_lintegral_ofReal (hterm_int j)
        (Eventually.of_forall fun _ => sq_nonneg _)).symm
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun _ => setIntegral_nonneg isOpen_Ioo.measurableSet fun _ _ => sq_nonneg _) hnorm_sum]
    exact ENNReal.ofReal_lt_top
  let E : ℝ → ℝ := fun t =>
    ∫ x in dom, (uF x t) ^ 2 + (uxF x t) ^ 2 + (uxxF x t) ^ 2 + (uxxxF x t) ^ 2
  let EN : ℕ → ℝ → ℝ := fun N t =>
    ∫ x in dom,
      (∑ j ∈ Finset.range N, mode j t * Real.sin (freq j * x)) ^ 2 +
      (∑ j ∈ Finset.range N, mode j t * freq j * Real.cos (freq j * x)) ^ 2 +
      (∑ j ∈ Finset.range N, -(mode j t * (freq j) ^ 2 * Real.sin (freq j * x))) ^ 2 +
      (∑ j ∈ Finset.range N, -(mode j t * (freq j) ^ 3 * Real.cos (freq j * x))) ^ 2
  have hEN_meas : ∀ N, AEStronglyMeasurable (EN N) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro N
    have hcont : Continuous (EN N) := by
      have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      simp_rw [EN, dom, interval_eq_Ioo h2pi]
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_
        0 (2 * Real.pi)
      have h1 : Continuous fun p : ℝ × ℝ =>
          ∑ j ∈ Finset.range N, mode j p.1 * Real.sin (freq j * p.2) :=
        continuous_finsetSum _ fun j _ =>
          ((continuous_mode j).comp continuous_fst).mul (by fun_prop)
      have h2 : Continuous fun p : ℝ × ℝ =>
          ∑ j ∈ Finset.range N, mode j p.1 * freq j * Real.cos (freq j * p.2) :=
        continuous_finsetSum _ fun j _ =>
          (((continuous_mode j).comp continuous_fst).mul continuous_const).mul (by fun_prop)
      have h3 : Continuous fun p : ℝ × ℝ =>
          ∑ j ∈ Finset.range N, -(mode j p.1 * (freq j) ^ 2 * Real.sin (freq j * p.2)) :=
        continuous_finsetSum _ fun j _ =>
          ((((continuous_mode j).comp continuous_fst).mul continuous_const).mul (by fun_prop)).neg
      have h4 : Continuous fun p : ℝ × ℝ =>
          ∑ j ∈ Finset.range N, -(mode j p.1 * (freq j) ^ 3 * Real.cos (freq j * p.2)) :=
        continuous_finsetSum _ fun j _ =>
          ((((continuous_mode j).comp continuous_fst).mul continuous_const).mul (by fun_prop)).neg
      exact (((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)).add (h4.pow 2)
    exact hcont.aestronglyMeasurable
  have hEN_tend : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ≠ 1 / 2 →
      Tendsto (fun N => EN N t) atTop (nhds (E t)) ∧
      E t ≤ (2 * Real.pi) * (M0 ^ 2 + M1 ^ 2 + M2 ^ 2) +
        Real.pi * ∑' j : ℕ, (mode j t * (freq j) ^ 3) ^ 2 := by
    intro t ht hne
    have hs0 := summable_pow_succ (r := 1 / 64) (by norm_num) (by norm_num)
    have hs1 := summable_pow_succ (r := 1 / 16) (by norm_num) (by norm_num)
    have hs2 := summable_pow_succ (r := 1 / 4) (by norm_num) (by norm_num)
    have hs3 := summable_mode_cube_of_ne_half ht.1.le hne
    let M3 := ∑' j, mode j t * (freq j) ^ 3
    have hsq : ∀ (N : ℕ) (g b : ℕ → ℝ), Summable b → (∀ j, |g j| ≤ b j) →
        (∑ j ∈ Finset.range N, g j) ^ 2 ≤ (∑' j, b j) ^ 2 := fun N g b hsb hgb => by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ => hgb j).trans
          (hsb.sum_le_tsum _ fun j _ => (abs_nonneg _).trans (hgb j)))
    have hb0 : ∀ j x, |mode j t * Real.sin (freq j * x)| ≤ (1 / 64 : ℝ) ^ (j + 1) := fun j x => by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
        (Real.abs_sin_le_one _)).trans (mode_mul_pow_le j ht.1.le).1
    have hb1 : ∀ j x, |mode j t * freq j * Real.cos (freq j * x)| ≤ (1 / 16 : ℝ) ^ (j + 1) :=
      fun j x => by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
          (Real.abs_cos_le_one _)).trans (mode_mul_pow_le j ht.1.le).2.1
    have hb2 : ∀ j x, |-(mode j t * (freq j) ^ 2 * Real.sin (freq j * x))| ≤
        (1 / 4 : ℝ) ^ (j + 1) := fun j x => by
      rw [abs_neg, abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
        (Real.abs_sin_le_one _)).trans (mode_mul_pow_le j ht.1.le).2.2
    have hb3 : ∀ j x, |-(mode j t * (freq j) ^ 3 * Real.cos (freq j * x))| ≤
        mode j t * (freq j) ^ 3 := fun j x => by
      have hnn : 0 ≤ mode j t * (freq j) ^ 3 :=
        mul_nonneg (mode_nonneg ht.1.le) (pow_nonneg (freq_pos j).le 3)
      rw [abs_neg, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)
    have hdom_N : ∀ N x,
        (∑ j ∈ Finset.range N, mode j t * Real.sin (freq j * x)) ^ 2 +
        (∑ j ∈ Finset.range N, mode j t * freq j * Real.cos (freq j * x)) ^ 2 +
        (∑ j ∈ Finset.range N, -(mode j t * (freq j) ^ 2 * Real.sin (freq j * x))) ^ 2 +
        (∑ j ∈ Finset.range N, -(mode j t * (freq j) ^ 3 * Real.cos (freq j * x))) ^ 2 ≤
        M0 ^ 2 + M1 ^ 2 + M2 ^ 2 + M3 ^ 2 := fun N x => by
      have q0 := hsq N _ _ hs0 (fun j => hb0 j x)
      have q1 := hsq N _ _ hs1 (fun j => hb1 j x)
      have q2 := hsq N _ _ hs2 (fun j => hb2 j x)
      have q3 := hsq N _ _ hs3 (fun j => hb3 j x)
      dsimp only [M0, M1, M2, M3]; linarith
    have htend : Tendsto (fun N => EN N t) atTop (nhds (E t)) :=
      tendsto_integral_of_dominated_convergence (fun _ => M0 ^ 2 + M1 ^ 2 + M2 ^ 2 + M3 ^ 2)
        (fun N => ((((continuous_finsetSum _ fun j _ => (by fun_prop : Continuous _)).pow 2).add
          ((continuous_finsetSum _ fun j _ => (by fun_prop : Continuous _)).pow 2)).add
          ((continuous_finsetSum _ fun j _ => (by fun_prop : Continuous _)).pow 2) |>.add
          ((continuous_finsetSum _ fun j _ =>
            (by fun_prop : Continuous _)).pow 2)).aestronglyMeasurable)
        (integrable_const _)
        (fun N => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hdom_N N x)
        (Eventually.of_forall fun x => by
          have p0 := (Summable.of_norm_bounded (f := fun j => mode j t * Real.sin (freq j * x))
            hs0 fun j => by rw [Real.norm_eq_abs]; exact hb0 j x).hasSum.tendsto_sum_nat
          have p1 := (Summable.of_norm_bounded
            (f := fun j => mode j t * freq j * Real.cos (freq j * x))
            hs1 fun j => by rw [Real.norm_eq_abs]; exact hb1 j x).hasSum.tendsto_sum_nat
          have p2 := (Summable.of_norm_bounded
            (f := fun j => -(mode j t * (freq j) ^ 2 * Real.sin (freq j * x)))
            hs2 fun j => by rw [Real.norm_eq_abs]; exact hb2 j x).hasSum.tendsto_sum_nat
          have p3 := (Summable.of_norm_bounded
            (f := fun j => -(mode j t * (freq j) ^ 3 * Real.cos (freq j * x)))
            hs3 fun j => by rw [Real.norm_eq_abs]; exact hb3 j x).hasSum.tendsto_sum_nat
          exact (((p0.pow 2).add (p1.pow 2)).add (p2.pow 2)).add (p3.pow 2))
    have hs3_sq : Summable (fun j => (mode j t * (freq j) ^ 3) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_) hs3
      have h0 : 0 ≤ mode j t * (freq j) ^ 3 :=
        mul_nonneg (mode_nonneg ht.1.le) (pow_nonneg (freq_pos j).le 3)
      have h1 : mode j t * (freq j) ^ 3 ≤ 1 := mode_freq_cube_le_one j ht.1.le
      nlinarith
    have hEN_bd : ∀ N, EN N t ≤ (2 * Real.pi) * (M0 ^ 2 + M1 ^ 2 + M2 ^ 2) +
        Real.pi * ∑' j, (mode j t * (freq j) ^ 3) ^ 2 := fun N => by
      let A : ℝ → ℝ := fun x =>
        (∑ j ∈ Finset.range N, mode j t * Real.sin (freq j * x)) ^ 2 +
        (∑ j ∈ Finset.range N, mode j t * freq j * Real.cos (freq j * x)) ^ 2 +
        (∑ j ∈ Finset.range N, -(mode j t * (freq j) ^ 2 * Real.sin (freq j * x))) ^ 2
      let B : ℝ → ℝ := fun x =>
        (∑ j ∈ Finset.range N, (-(mode j t * (freq j) ^ 3)) * Real.cos (freq j * x)) ^ 2
      have hAc : Continuous A :=
        (((continuous_finsetSum _ fun j _ => by fun_prop).pow 2).add
          ((continuous_finsetSum _ fun j _ => by fun_prop).pow 2)).add
          ((continuous_finsetSum _ fun j _ => by fun_prop).pow 2)
      have hBc : Continuous B := (continuous_finsetSum _ fun j _ => by fun_prop).pow 2
      have hAbd : ∀ x, A x ≤ M0 ^ 2 + M1 ^ 2 + M2 ^ 2 := fun x => by
        have q0 := hsq N _ _ hs0 (fun j => hb0 j x)
        have q1 := hsq N _ _ hs1 (fun j => hb1 j x)
        have q2 := hsq N _ _ hs2 (fun j => hb2 j x)
        dsimp only [A, M0, M1, M2]; linarith
      have hiA : IntegrableOn A dom volume :=
        Integrable.of_bound hAc.aestronglyMeasurable (M0 ^ 2 + M1 ^ 2 + M2 ^ 2)
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [A]; positivity)]; exact hAbd x)
      have hiB : IntegrableOn B dom volume :=
        Integrable.of_bound hBc.aestronglyMeasurable (M0 ^ 2 + M1 ^ 2 + M2 ^ 2 + M3 ^ 2)
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have h := hdom_N N x
            have hA0 : 0 ≤ A x := by dsimp only [A]; positivity
            have hBeq : B x = (∑ j ∈ Finset.range N,
                -(mode j t * (freq j) ^ 3 * Real.cos (freq j * x))) ^ 2 := by
              dsimp only [B]; simp only [neg_mul]
            linarith)
      have hEN_eq : EN N t = (∫ x in dom, A x) + ∫ x in dom, B x := by
        rw [← integral_add hiA hiB]
        exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun x _ => by
          change _ = A x + B x; dsimp only [A, B]; simp only [neg_mul]
      rw [hEN_eq]
      have hIA : (∫ x in dom, A x) ≤ (2 * Real.pi) * (M0 ^ 2 + M1 ^ 2 + M2 ^ 2) := by
        calc (∫ x in dom, A x) ≤ ∫ _ in dom, (M0 ^ 2 + M1 ^ 2 + M2 ^ 2) :=
              setIntegral_mono hiA (integrable_const _) hAbd
          _ = _ := by rw [setIntegral_const, smul_eq_mul, Measure.real, volume_dom_toReal]
      have hIB : (∫ x in dom, B x) ≤ Real.pi * ∑' j, (mode j t * (freq j) ^ 3) ^ 2 := by
        dsimp only [B]
        rw [integral_sq_cos_sum]
        simp only [neg_sq]
        exact mul_le_mul_of_nonneg_left (hs3_sq.sum_le_tsum _ fun _ _ => sq_nonneg _)
          Real.pi_pos.le
      linarith
    exact ⟨htend, le_of_tendsto' htend hEN_bd⟩
  have hE_meas : AEStronglyMeasurable E (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hEN_meas
      (by filter_upwards [ae_ne_half] with t ⟨ht, hne⟩ using (hEN_tend t ht hne).1)
  have hE_int : IntegrableOn E (Set.Ioo (0 : ℝ) 1) volume :=
    hsub_int.mono' hE_meas (by
      filter_upwards [ae_ne_half] with t ⟨ht, hne⟩
      have hEnn : 0 ≤ E t :=
        setIntegral_nonneg isOpen_Ioo.measurableSet fun _ _ => by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hEnn]
      exact (hEN_tend t ht hne).2)
  exact ⟨uxF, uxxF, uxxxF, hae_h3, hwm0, hwm1, hwm2, hwm3, hE_int⟩

lemma satisfiesPDE_uF : SatisfiesPDE dom 1 uF uxF uxxF utF a1 a0 a0 a0 a5 := by
  have : IsFiniteMeasure (volume.restrict dom) := finiteMeasure_dom
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  refine ⟨fun φ ψ hφ _ _ hψ _ hψs => ?_,
    fun _ _ => Eventually.of_forall fun x => by simp [utF, a1, a0]⟩
  have hψ0 : ψ 0 = 0 := by
    by_contra hne
    exact lt_irrefl (0 : ℝ) (hψs (subset_closure (Function.mem_support.mpr hne))).1
  have hψ1 : ψ 1 = 0 := by
    by_contra hne
    exact lt_irrefl (1 : ℝ) (hψs (subset_closure (Function.mem_support.mpr hne))).2
  obtain ⟨Cφ, hCφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ.continuous.continuousOn : ContinuousOn φ (Set.Icc 0 (2 * Real.pi)))
  have hCφ_nn : 0 ≤ Cφ := (norm_nonneg (φ 0)).trans (hCφ 0 ⟨le_rfl, by positivity⟩)
  let cφ : ℕ → ℝ := fun j => ∫ x in dom, Real.sin (freq j * x) * φ x
  have hmode_ibp : ∀ j : ℕ,
      (∫ t in Set.Ioo (0 : ℝ) 1, mode j t * deriv ψ t) =
        -∫ t in Set.Ioo (0 : ℝ) 1, (-lam j * mode j t + amp j * pulse j t) * ψ t := fun j => by
    let dm : ℝ → ℝ := fun t => -lam j * mode j t + amp j * pulse j t
    have hdmc : Continuous dm :=
      (continuous_const.mul (continuous_mode j)).add (continuous_const.mul (continuous_pulse j))
    have hψdc : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
    have hprod : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => mode j s * ψ s) (dm t * ψ t + mode j t * deriv ψ t) t :=
      fun t _ => (hasDerivAt_mode j t).mul
        ((hψ.differentiable (by simp)).differentiableAt.hasDerivAt)
    have hi1 : IntervalIntegrable (fun t => dm t * ψ t) volume 0 1 :=
      (hdmc.mul hψ.continuous).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t => mode j t * deriv ψ t) volume 0 1 :=
      ((continuous_mode j).mul hψdc).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hi1.add hi2)
    rw [hψ0, hψ1, mul_zero, mul_zero, sub_self, intervalIntegral.integral_add hi1 hi2] at hftc
    rw [interval_eq_Ioo (by norm_num : (0 : ℝ) ≤ 1),
        interval_eq_Ioo (by norm_num : (0 : ℝ) ≤ 1)]
    linarith
  have hcφ_le : ∀ j, |cφ j| ≤ 2 * Real.pi * Cφ := fun j => by
    rw [← Real.norm_eq_abs]
    have hni : ‖cφ j‖ ≤ ∫ x in dom, ‖Real.sin (freq j * x) * φ x‖ :=
      MeasureTheory.norm_integral_le_integral_norm (μ := volume.restrict dom)
        (fun x => Real.sin (freq j * x) * φ x)
    have hif_c : Continuous (fun x => ‖Real.sin (freq j * x) * φ x‖) := by fun_prop
    have hif : IntegrableOn (fun x => ‖Real.sin (freq j * x) * φ x‖) dom volume :=
      (hif_c.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hic : IntegrableOn (fun _ : ℝ => Cφ) dom volume :=
      integrableOn_const (by rw [dom, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hmo : (∫ x in dom, ‖Real.sin (freq j * x) * φ x‖) ≤ ∫ _ in dom, Cφ :=
      setIntegral_mono_on hif hic isOpen_Ioo.measurableSet fun x hx => by
        rw [norm_mul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans
          (hCφ x ⟨hx.1.le, hx.2.le⟩)
    have hce : (∫ _ in dom, Cφ) = 2 * Real.pi * Cφ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, volume_dom_toReal]
    exact hni.trans (hmo.trans_eq hce)
  have hswap : ∀ (b : ℕ → ℝ → ℝ) (M : ℕ → ℝ),
      Summable M → (∀ j, Continuous (b j)) →
      (∀ j, ∀ t ∈ Set.Ioo (0 : ℝ) 1, |b j t| ≤ M j) →
      ∀ (ξ : ℝ → ℝ), Continuous ξ →
        Tendsto (fun N => ∑ j ∈ Finset.range N, cφ j * ∫ t in Set.Ioo (0 : ℝ) 1, b j t * ξ t)
          atTop (nhds (∫ t in Set.Ioo (0 : ℝ) 1,
            (∫ x in dom, (∑' j, b j t * Real.sin (freq j * x)) * φ x) * ξ t)) := by
    intro b M hM hbc hbd ξ hξ
    obtain ⟨Cξ, hCξ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hξ.continuousOn : ContinuousOn ξ (Set.Icc 0 1))
    have hφ_int : IntegrableOn φ dom volume :=
      (hφ.continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hinner : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ x in dom, (∑' j, b j t * Real.sin (freq j * x)) * φ x) =
          ∑' j, b j t * cφ j := by
      intro t ht
      have hlim : Tendsto (fun N => ∑ j ∈ Finset.range N, b j t * cφ j) atTop
          (nhds (∫ x in dom, (∑' j, b j t * Real.sin (freq j * x)) * φ x)) := by
        have heq : ∀ N, (∑ j ∈ Finset.range N, b j t * cφ j) =
            ∫ x in dom, (∑ j ∈ Finset.range N, b j t * Real.sin (freq j * x)) * φ x := fun N => by
          simp_rw [Finset.sum_mul]
          rw [integral_finsetSum _ fun j _ =>
            (hφ_int.norm.const_mul |b j t|).mono'
              ((by fun_prop : Continuous _).aestronglyMeasurable)
              (Eventually.of_forall fun x => by
                rw [norm_mul, Real.norm_eq_abs, abs_mul]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
                  (norm_nonneg _))]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [mul_assoc]; rw [integral_const_mul]
        simp_rw [heq]
        exact tendsto_integral_of_dominated_convergence (fun x => (∑' j, M j) * ‖φ x‖)
          (fun N => ((continuous_finsetSum _ fun j _ =>
            (by fun_prop : Continuous _)).mul hφ.continuous).aestronglyMeasurable)
          (hφ_int.norm.const_mul _)
          (fun N => Eventually.of_forall fun x => by
            rw [norm_mul, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun j _ => by
                rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
                  (Real.abs_sin_le_one _)).trans (hbd j t ht)).trans
                (hM.sum_le_tsum _ fun j _ => (abs_nonneg _).trans (hbd j t ht))))
          (Eventually.of_forall fun x =>
            (Summable.of_norm_bounded hM fun j => by
              rw [Real.norm_eq_abs, abs_mul]
              exact (mul_le_of_le_one_right (abs_nonneg _)
                (Real.abs_sin_le_one _)).trans (hbd j t ht)).hasSum.tendsto_sum_nat.mul_const _)
      have hs : Summable (fun j => b j t * cφ j) :=
        Summable.of_norm_bounded (hM.mul_right (2 * Real.pi * Cφ)) fun j => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul (hbd j t ht) (hcφ_le j) (abs_nonneg _)
            ((abs_nonneg _).trans (hbd j t ht))
      exact tendsto_nhds_unique hlim hs.hasSum.tendsto_sum_nat
    have hsum_eq : ∀ N,
        (∑ j ∈ Finset.range N, cφ j * ∫ t in Set.Ioo (0 : ℝ) 1, b j t * ξ t) =
          ∫ t in Set.Ioo (0 : ℝ) 1, (∑ j ∈ Finset.range N, b j t * cφ j) * ξ t := fun N => by
      simp_rw [Finset.sum_mul]
      have hti : ∀ j ∈ Finset.range N,
          IntegrableOn (fun t => b j t * cφ j * ξ t) (Set.Ioo (0 : ℝ) 1) volume := fun j _ =>
        ((((hbc j).mul continuous_const).mul hξ).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      rw [integral_finsetSum (Finset.range N) hti]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (fun t => b j t * cφ j * ξ t) = fun t => cφ j * (b j t * ξ t) := by ext t; ring
      rw [this, integral_const_mul]
    simp_rw [hsum_eq]
    have hcongr : (∫ t in Set.Ioo (0 : ℝ) 1,
          (∫ x in dom, (∑' j, b j t * Real.sin (freq j * x)) * φ x) * ξ t) =
        ∫ t in Set.Ioo (0 : ℝ) 1, (∑' j, b j t * cφ j) * ξ t :=
      setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht =>
        congrArg (· * ξ t) (hinner t ht)
    rw [hcongr]
    exact tendsto_integral_of_dominated_convergence
      (fun _ => (∑' j, M j) * (2 * Real.pi * Cφ) * Cξ)
      (fun N => ((continuous_finsetSum _ fun j _ =>
        (hbc j).mul continuous_const).mul hξ).aestronglyMeasurable)
      (integrable_const _)
      (fun N => (ae_restrict_mem isOpen_Ioo.measurableSet).mono fun t ht => by
        rw [Real.norm_eq_abs, abs_mul]
        have hMnn : 0 ≤ ∑' j, M j := tsum_nonneg fun j => (abs_nonneg _).trans (hbd j t ht)
        refine mul_le_mul ?_ (by simpa only [Real.norm_eq_abs] using hCξ t ⟨ht.1.le, ht.2.le⟩)
          (abs_nonneg _) (by positivity)
        calc |∑ j ∈ Finset.range N, b j t * cφ j|
            ≤ ∑ j ∈ Finset.range N, M j * (2 * Real.pi * Cφ) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
                rw [abs_mul]
                exact mul_le_mul (hbd j t ht) (hcφ_le j) (abs_nonneg _)
                  ((abs_nonneg _).trans (hbd j t ht)))
          _ ≤ (∑' j, M j) * (2 * Real.pi * Cφ) := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right
                (hM.sum_le_tsum _ fun j _ => (abs_nonneg _).trans (hbd j t ht)) (by positivity))
      ((ae_restrict_mem isOpen_Ioo.measurableSet).mono fun t ht =>
        (Summable.of_norm_bounded (hM.mul_right (2 * Real.pi * Cφ)) fun j => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hbd j t ht) (hcφ_le j) (abs_nonneg _)
            ((abs_nonneg _).trans (hbd j t ht))).hasSum.tendsto_sum_nat.mul_const (ξ t))
  have hlhs := hswap mode (fun j => (1 / 64 : ℝ) ^ (j + 1))
    (summable_pow_succ (by norm_num) (by norm_num)) continuous_mode
    (fun j t ht => (mode_mul_pow_le j ht.1.le).1) (deriv ψ) (hψ.continuous_deriv (by simp))
  let dm : ℕ → ℝ → ℝ := fun j t => -lam j * mode j t + amp j * pulse j t
  have hdm_bd : ∀ j, ∀ t ∈ Set.Ioo (0 : ℝ) 1, |dm j t| ≤ 2 * (1 / 4 : ℝ) ^ (j + 1) := by
    intro j t ht
    dsimp only [dm]
    have h1 : |-lam j * mode j t| ≤ (1 / 4 : ℝ) ^ (j + 1) := by
      rw [lam_eq_sq, neg_mul, abs_neg, mul_comm]; exact (mode_mul_pow_le j ht.1.le).2.2
    have h2 : |amp j * pulse j t| ≤ (1 / 4 : ℝ) ^ (j + 1) := by
      rw [abs_mul, abs_of_pos (amp_pos j), abs_of_nonneg (pulse_nonneg j t)]
      exact (mul_le_of_le_one_right (amp_pos j).le (pulse_le_one j t)).trans (amp_le_inv_freq j)
    linarith [abs_add_le (-lam j * mode j t) (amp j * pulse j t)]
  have hrhs := hswap dm (fun j => 2 * (1 / 4 : ℝ) ^ (j + 1))
    ((summable_pow_succ (by norm_num) (by norm_num)).mul_left 2)
    (fun j => (continuous_const.mul (continuous_mode j)).add
      (continuous_const.mul (continuous_pulse j)))
    hdm_bd ψ hψ.continuous
  have hut_eq : ∀ x, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (∑' j, dm j t * Real.sin (freq j * x)) = utF x t := fun x t ht => by
    have hs1 : Summable (fun j => -(mode j t * (freq j) ^ 2 * Real.sin (freq j * x))) :=
      Summable.of_norm_bounded (summable_pow_succ (r := 1 / 4) (by norm_num) (by norm_num))
        fun j => by
          rw [Real.norm_eq_abs, abs_neg, abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
            (mode_mul_pow_le j ht.1.le).2.2
    have hs2 : Summable (fun j => amp j * pulse j t * Real.sin (freq j * x)) :=
      Summable.of_norm_bounded (summable_pow_succ (r := 1 / 4) (by norm_num) (by norm_num))
        fun j => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (amp_pos j),
              abs_of_nonneg (pulse_nonneg j t)]
          exact (mul_le_of_le_one_right (mul_nonneg (amp_pos j).le (pulse_nonneg j t))
            (Real.abs_sin_le_one _)).trans
            ((mul_le_of_le_one_right (amp_pos j).le (pulse_le_one j t)).trans (amp_le_inv_freq j))
    unfold utF uxxF a5
    rw [← hs1.tsum_add hs2]
    refine tsum_congr fun j => ?_
    dsimp only [dm]; rw [lam_eq_sq]; ring
  have hrhs' : Tendsto
      (fun N => -(∑ j ∈ Finset.range N, cφ j * ∫ t in Set.Ioo (0 : ℝ) 1, dm j t * ψ t))
      atTop (nhds (-∫ t in Set.Ioo (0 : ℝ) 1, (∫ x in dom, utF x t * φ x) * ψ t)) := by
    have hc : (∫ t in Set.Ioo (0 : ℝ) 1,
          (∫ x in dom, (∑' j, dm j t * Real.sin (freq j * x)) * φ x) * ψ t) =
        ∫ t in Set.Ioo (0 : ℝ) 1, (∫ x in dom, utF x t * φ x) * ψ t :=
      setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
        simp_rw [hut_eq _ t ht]
    rw [← hc]; exact hrhs.neg
  have hseq : (fun N => ∑ j ∈ Finset.range N,
        cφ j * ∫ t in Set.Ioo (0 : ℝ) 1, mode j t * deriv ψ t) =
      fun N => -(∑ j ∈ Finset.range N, cφ j * ∫ t in Set.Ioo (0 : ℝ) 1, dm j t * ψ t) := by
    ext N; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hmode_ibp j, mul_neg]
  rw [hseq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs'

/-! ### Section 4: Failure of `∂_t u ∈ C([0, 1]; H¹(Ω₀))` at the interior time `t = 1/2` -/

lemma contTimeL2_add {v₁ v₂ : ℝ → ℝ → ℝ}
    (h₁ : ContTimeL2 dom 1 v₁) (h₂ : ContTimeL2 dom 1 v₂) :
    ContTimeL2 dom 1 (fun x t => v₁ x t + v₂ x t) := by
  refine ⟨fun t ht => (h₁.1 t ht).add (h₂.1 t ht), fun t₀ ht₀ => ?_⟩
  have h0 : Tendsto (fun t => 2 * (∫ x in dom, (v₁ x t - v₁ x t₀) ^ 2) +
      2 * (∫ x in dom, (v₂ x t - v₂ x t₀) ^ 2))
      (nhdsWithin t₀ (Set.Icc 0 1)) (nhds 0) := by
    simpa using ((h₁.2 t₀ ht₀).const_mul 2).add ((h₂.2 t₀ ht₀).const_mul 2)
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ =>
    setIntegral_nonneg isOpen_Ioo.measurableSet fun _ _ => sq_nonneg _)
    (eventually_nhdsWithin_of_forall fun t ht => ?_) h0
  have hi1 : IntegrableOn (fun x => (v₁ x t - v₁ x t₀) ^ 2) dom volume :=
    ((h₁.1 t ht).sub (h₁.1 t₀ ht₀)).integrable_sq
  have hi2 : IntegrableOn (fun x => (v₂ x t - v₂ x t₀) ^ 2) dom volume :=
    ((h₂.1 t ht).sub (h₂.1 t₀ ht₀)).integrable_sq
  have hi12 : IntegrableOn (fun x => (v₁ x t + v₂ x t - (v₁ x t₀ + v₂ x t₀)) ^ 2) dom volume :=
    (((h₁.1 t ht).add (h₂.1 t ht)).sub ((h₁.1 t₀ ht₀).add (h₂.1 t₀ ht₀))).integrable_sq
  calc (∫ x in dom, (v₁ x t + v₂ x t - (v₁ x t₀ + v₂ x t₀)) ^ 2)
      ≤ ∫ x in dom, (2 * (v₁ x t - v₁ x t₀) ^ 2 + 2 * (v₂ x t - v₂ x t₀) ^ 2) :=
        setIntegral_mono hi12 (by exact (hi1.const_mul 2).add (hi2.const_mul 2) :
          IntegrableOn (fun x => 2 * (v₁ x t - v₁ x t₀) ^ 2 + 2 * (v₂ x t - v₂ x t₀) ^ 2)
            dom volume) fun x => by
          nlinarith [sq_nonneg ((v₁ x t - v₁ x t₀) - (v₂ x t - v₂ x t₀))]
    _ = 2 * (∫ x in dom, (v₁ x t - v₁ x t₀) ^ 2) +
        2 * (∫ x in dom, (v₂ x t - v₂ x t₀) ^ 2) := by
        rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2),
            integral_const_mul, integral_const_mul]

lemma l2_pairing_abs_le {f g : ℝ → ℝ} (hf : InL2 dom f) (hg : InL2 dom g) :
    |∫ x in dom, f x * g x| ≤
      Real.sqrt (∫ x in dom, (f x) ^ 2) * Real.sqrt (∫ x in dom, (g x) ^ 2) := by
  have h1 : |∫ x in dom, f x * g x| ≤ ∫ x in dom, |f x * g x| := by
    rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm (fun x => f x * g x)
  refine h1.trans ?_
  let Bf := ∫ x in dom, (f x) ^ 2
  let Bg := ∫ x in dom, (g x) ^ 2
  have hBf_nn : 0 ≤ Bf := setIntegral_nonneg isOpen_Ioo.measurableSet fun _ _ => sq_nonneg _
  have hBg_nn : 0 ≤ Bg := setIntegral_nonneg isOpen_Ioo.measurableSet fun _ _ => sq_nonneg _
  by_cases hBf0 : Bf = 0
  · have h0ae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf.integrable_sq).mp hBf0
    have hz : (∫ x in dom, |f x * g x|) = 0 :=
      integral_eq_zero_of_ae (h0ae.mono fun x hx => by simp [sq_eq_zero_iff.mp hx])
    rw [hz]; change 0 ≤ Real.sqrt Bf * Real.sqrt Bg; rw [hBf0, Real.sqrt_zero, zero_mul]
  · have hBf : 0 < Bf := lt_of_le_of_ne hBf_nn (Ne.symm hBf0)
    by_cases hBg0 : Bg = 0
    · have h0ae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hg.integrable_sq).mp hBg0
      have hz : (∫ x in dom, |f x * g x|) = 0 :=
        integral_eq_zero_of_ae (h0ae.mono fun x hx => by simp [sq_eq_zero_iff.mp hx])
      rw [hz]; change 0 ≤ Real.sqrt Bf * Real.sqrt Bg; rw [hBg0, Real.sqrt_zero, mul_zero]
    · have hBg : 0 < Bg := lt_of_le_of_ne hBg_nn (Ne.symm hBg0)
      let sf := Real.sqrt Bf
      let sg := Real.sqrt Bg
      have hsf : 0 < sf := Real.sqrt_pos.mpr hBf
      have hsg : 0 < sg := Real.sqrt_pos.mpr hBg
      have hpt : ∀ x, |f x * g x| ≤
          (sg / (2 * sf)) * (f x) ^ 2 + (sf / (2 * sg)) * (g x) ^ 2 := fun x => by
        rw [abs_mul]
        have hab : 2 * sg * sf * (|f x| * |g x|) ≤ sg ^ 2 * (f x) ^ 2 + sf ^ 2 * (g x) ^ 2 := by
          nlinarith [sq_nonneg (sg * |f x| - sf * |g x|), sq_abs (f x), sq_abs (g x)]
        have hdiv := div_le_div_of_nonneg_right hab (show 0 ≤ 2 * sg * sf by positivity)
        have hl : 2 * sg * sf * (|f x| * |g x|) / (2 * sg * sf) = |f x| * |g x| := by
          field_simp [hsf.ne', hsg.ne']
        have hr : (sg ^ 2 * (f x) ^ 2 + sf ^ 2 * (g x) ^ 2) / (2 * sg * sf) =
            (sg / (2 * sf)) * (f x) ^ 2 + (sf / (2 * sg)) * (g x) ^ 2 := by
          field_simp [hsf.ne', hsg.ne']
        linarith
      calc (∫ x in dom, |f x * g x|)
          ≤ ∫ x in dom, ((sg / (2 * sf)) * (f x) ^ 2 + (sf / (2 * sg)) * (g x) ^ 2) :=
            setIntegral_mono (hf.integrable_mul hg).norm
              (by exact (hf.integrable_sq.const_mul _).add (hg.integrable_sq.const_mul _) :
                IntegrableOn (fun x => (sg / (2 * sf)) * (f x) ^ 2 + (sf / (2 * sg)) * (g x) ^ 2)
                  dom volume) hpt
        _ = (sg / (2 * sf)) * sf ^ 2 + (sf / (2 * sg)) * sg ^ 2 := by
            rw [integral_add (hf.integrable_sq.const_mul _) (hg.integrable_sq.const_mul _),
                integral_const_mul, integral_const_mul]
            have qf : sf ^ 2 = Bf := Real.sq_sqrt hBf.le
            have qg : sg ^ 2 = Bg := Real.sq_sqrt hBg.le
            rw [qf, qg]
        _ = sf * sg := by field_simp [hsf.ne', hsg.ne']; ring

lemma continuousOn_pairing {v : ℝ → ℝ → ℝ} (hv : ContTimeL2 dom 1 v)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContinuousOn (fun t => ∫ x in dom, v x t * φ x) (Set.Icc 0 1) := by
  have : IsFiniteMeasure (volume.restrict dom) := finiteMeasure_dom
  have hφ_L2 : InL2 dom φ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hφ.continuous.continuousOn : ContinuousOn φ (Set.Icc 0 (2 * Real.pi)))
    exact MemLp.of_bound hφ.continuous.aestronglyMeasurable C
      ((ae_restrict_mem isOpen_Ioo.measurableSet).mono fun x hx => hC x ⟨hx.1.le, hx.2.le⟩)
  intro t₀ ht₀
  have hsq : Tendsto (fun t => Real.sqrt (∫ x in dom, (v x t - v x t₀) ^ 2) *
        Real.sqrt (∫ x in dom, (φ x) ^ 2))
      (nhdsWithin t₀ (Set.Icc 0 1)) (nhds 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp (hv.2 t₀ ht₀)).mul_const _
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(∫ x in dom, v x t * φ x) - ∫ x in dom, v x t₀ * φ x| ≤
        Real.sqrt (∫ x in dom, (v x t - v x t₀) ^ 2) * Real.sqrt (∫ x in dom, (φ x) ^ 2) := by
    intro t ht
    have hsub : (∫ x in dom, v x t * φ x) - ∫ x in dom, v x t₀ * φ x =
        ∫ x in dom, (v x t - v x t₀) * φ x := by
      have him1 : IntegrableOn (fun x => v x t * φ x) dom volume :=
        (hv.1 t ht).integrable_mul hφ_L2
      have him2 : IntegrableOn (fun x => v x t₀ * φ x) dom volume :=
        (hv.1 t₀ ht₀).integrable_mul hφ_L2
      rw [← integral_sub him1 him2]
      exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun x _ => (sub_mul _ _ _).symm
    rw [hsub]
    exact l2_pairing_abs_le ((hv.1 t ht).sub (hv.1 t₀ ht₀)) hφ_L2
  rw [ContinuousWithinAt, ← tendsto_sub_nhds_zero_iff]
  have hsqn : Tendsto (fun t => -(Real.sqrt (∫ x in dom, (v x t - v x t₀) ^ 2) *
        Real.sqrt (∫ x in dom, (φ x) ^ 2))) (nhdsWithin t₀ (Set.Icc 0 1)) (nhds 0) := by
    simpa using hsq.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hsqn hsq
    (eventually_nhdsWithin_of_forall fun t ht => (abs_le.mp (hbd t ht)).1)
    (eventually_nhdsWithin_of_forall fun t ht => (abs_le.mp (hbd t ht)).2)

lemma eq_zero_at_half_of_test {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1))
    (htest : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Set.Ioo (0 : ℝ) 1 → (∫ t in Set.Ioo (0 : ℝ) 1, h t * ψ t) = 0) :
    h (1 / 2) = 0 := by
  have hnot_pos : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) →
      (∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Set.Ioo (0 : ℝ) 1 → (∫ t in Set.Ioo (0 : ℝ) 1, f t * ψ t) = 0) →
      ¬ 0 < f (1 / 2) := by
    intro f hf hft hpos
    have hca : ContinuousAt f (1 / 2) :=
      hf.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    obtain ⟨δ, hδ, hcl⟩ := Metric.continuousAt_iff.mp hca (f (1 / 2) / 2) (half_pos hpos)
    let r : ℝ := min (δ / 3) (1 / 8)
    have hr : 0 < r := lt_min (by linarith) (by norm_num)
    let ψ : ContDiffBump (1 / 2 : ℝ) := ⟨r, 2 * r, hr, by linarith⟩
    have hsupp : tsupport (ψ : ℝ → ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := by
      rw [ψ.tsupport_eq]
      intro t ht
      rw [Metric.mem_closedBall, Real.dist_eq] at ht
      have h2r : 2 * r ≤ 1 / 4 := by linarith [show r ≤ 1 / 8 from min_le_right _ _]
      have := abs_le.mp (ht.trans h2r)
      exact ⟨by linarith, by linarith⟩
    have hf_ge : ∀ t ∈ Metric.ball (1 / 2 : ℝ) (2 * r), f (1 / 2) / 2 ≤ f t := fun t ht => by
      have hd : dist t (1 / 2) < δ := lt_of_lt_of_le (Metric.mem_ball.mp ht)
        (by linarith [show r ≤ δ / 3 from min_le_left _ _])
      linarith [(abs_lt.mp (by simpa only [Real.dist_eq] using hcl hd)).1]
    have hnn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f t * ψ t := fun t _ => by
      by_cases hb : t ∈ Metric.ball (1 / 2 : ℝ) (2 * r)
      · exact mul_nonneg ((half_pos hpos).le.trans (hf_ge t hb)) ψ.nonneg
      · have h0 : (ψ : ℝ → ℝ) t = 0 := Function.notMem_support.mp (by rwa [ψ.support_eq])
        rw [h0, mul_zero]
    have hint : IntegrableOn (fun t => f t * ψ t) (Set.Ioo (0 : ℝ) 1) volume :=
      ((hf.mul (ψ.contDiff (n := (⊤ : ℕ∞))).continuous.continuousOn).integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hsub_I : Set.Icc (1 / 2 - r) (1 / 2 + r) ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht => by
      have : r ≤ 1 / 8 := min_le_right _ _
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlow : (f (1 / 2) / 2) * (2 * r) ≤ ∫ t in Set.Ioo (0 : ℝ) 1, f t * ψ t := by
      have h1 : (∫ t in Set.Icc (1 / 2 - r) (1 / 2 + r), f t * ψ t) ≤
          ∫ t in Set.Ioo (0 : ℝ) 1, f t * ψ t :=
        setIntegral_mono_set hint ((ae_restrict_mem isOpen_Ioo.measurableSet).mono hnn)
          (Eventually.of_forall hsub_I)
      have h2 : (∫ _ in Set.Icc (1 / 2 - r) (1 / 2 + r), f (1 / 2) / 2) ≤
          ∫ t in Set.Icc (1 / 2 - r) (1 / 2 + r), f t * ψ t := by
        refine setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
          (hint.mono_set hsub_I) measurableSet_Icc fun t ht => ?_
        have hcb : t ∈ Metric.closedBall (1 / 2 : ℝ) r := by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [ψ.one_of_mem_closedBall hcb, mul_one]
        exact hf_ge t (Metric.closedBall_subset_ball (by linarith) hcb)
      have h3 : (∫ _ in Set.Icc (1 / 2 - r) (1 / 2 + r), f (1 / 2) / 2) =
          (f (1 / 2) / 2) * (2 * r) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]
        ring
      linarith
    have hzero := hft ψ (ψ.contDiff (n := (⊤ : ℕ∞))) ψ.hasCompactSupport hsupp
    have : 0 < (f (1 / 2) / 2) * (2 * r) := by positivity
    linarith
  have h1 := hnot_pos h hh htest
  have h2 := hnot_pos (fun t => -h t) hh.neg fun ψ hψ hcs hs => by
    simp_rw [neg_mul]; rw [integral_neg, htest ψ hψ hcs hs, neg_zero]
  simp only [not_lt] at h1 h2
  linarith

/-- Boundary-cutoff integration by parts against `cos(k_j x)` on `(0, 2π)`. -/
lemma weakDeriv_cos_pairing {g w : ℝ → ℝ}
    (hg : Continuous g) (hg0 : g 0 = 0) (hg2 : g (2 * Real.pi) = 0)
    (hw : InL2 dom w) (hweak : IsWeakDeriv dom g w) (j : ℕ) :
    (∫ x in dom, w x * Real.cos (freq j * x)) =
      freq j * ∫ x in dom, g x * Real.sin (freq j * x) := by
  have : IsFiniteMeasure (volume.restrict dom) := finiteMeasure_dom
  have hw1 : IntegrableOn w dom volume := integrableOn_of_inL2 hw
  have hg1 : IntegrableOn g dom volume :=
    (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  let χ₀ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let ρ : ℝ → ℝ := fun s => 1 - χ₀ s
  have hρ_sm : ContDiff ℝ ∞ ρ := contDiff_const.sub (χ₀.contDiff (n := (⊤ : ℕ∞)))
  have hρ_zero : ∀ s : ℝ, |s| ≤ 1 → ρ s = 0 := fun s hs => by
    have : (χ₀ : ℝ → ℝ) s = 1 :=
      χ₀.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using hs)
    dsimp only [ρ]; linarith
  have hρ_one : ∀ s : ℝ, 2 ≤ |s| → ρ s = 1 := fun s hs => by
    have hnot : s ∉ Metric.ball (0 : ℝ) 2 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]; exact hs
    have : (χ₀ : ℝ → ℝ) s = 0 := Function.notMem_support.mp (by rwa [χ₀.support_eq])
    dsimp only [ρ]; linarith
  have hρ_01 : ∀ s : ℝ, 0 ≤ ρ s ∧ ρ s ≤ 1 := fun s =>
    ⟨by dsimp only [ρ]; linarith [χ₀.le_one (x := s)],
     by dsimp only [ρ]; linarith [χ₀.nonneg' s]⟩
  obtain ⟨Cρ, hCρ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hρ_sm.continuous_deriv (by simp)).continuousOn : ContinuousOn (deriv ρ) (Set.Icc (-3) 3))
  have hCρ_nn : 0 ≤ Cρ := (norm_nonneg (deriv ρ 0)).trans (hCρ 0 ⟨by norm_num, by norm_num⟩)
  have hdρ_bd : ∀ s : ℝ, |deriv ρ s| ≤ Cρ := fun s => by
    by_cases hs : |s| ≤ 3
    · have := abs_le.mp hs
      simpa only [Real.norm_eq_abs] using hCρ s ⟨this.1, this.2⟩
    · push Not at hs
      have hopen : IsOpen {u : ℝ | 2 < |u|} := isOpen_lt continuous_const continuous_abs
      have hs2 : 2 < |s| := by linarith
      have hev : ρ =ᶠ[nhds s] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hs2) fun u (hu : 2 < |u|) => hρ_one u hu.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact hCρ_nn
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 4)
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp only [ε]; positivity
  have hε_small : ∀ n, ε n ≤ 1 / 4 := fun n =>
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_tend : Tendsto ε atTop (nhds 0) := by
    have hsh : Tendsto (fun n : ℕ => 1 / (((n + 3 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3)
    exact hsh.congr fun n => by dsimp only [ε, Function.comp_apply]; push_cast; ring
  let η : ℕ → ℝ → ℝ := fun n x => ρ (x / ε n) * ρ ((2 * Real.pi - x) / ε n)
  have hη_sm : ∀ n, ContDiff ℝ ∞ (η n) := fun n =>
    (hρ_sm.comp (contDiff_id.div_const (ε n))).mul
      (hρ_sm.comp ((contDiff_const.sub contDiff_id).div_const (ε n)))
  let ηc : ℕ → ℝ → ℝ := fun n x =>
    @ite ℝ (x ∈ dom) (Classical.propDecidable _) (η n x) 0
  have hηc_pos : ∀ {n x}, x ∈ dom → ηc n x = η n x := fun h => if_pos h
  have hηc_neg : ∀ {n x}, x ∉ dom → ηc n x = 0 := fun h => if_neg h
  have hηc_zero : ∀ n x, (x ≤ ε n ∨ 2 * Real.pi - ε n ≤ x) → ηc n x = 0 := by
    intro n x hx
    have hεp := hε_pos n
    by_cases hxd : x ∈ dom
    · rw [hηc_pos hxd]
      rcases hx with h1 | h2
      · have habs : |x / ε n| ≤ 1 := by
          rw [abs_div, abs_of_pos hεp, div_le_one hεp, abs_of_pos hxd.1]; exact h1
        dsimp only [η]; rw [hρ_zero _ habs, zero_mul]
      · have habs : |(2 * Real.pi - x) / ε n| ≤ 1 := by
          rw [abs_div, abs_of_pos hεp, div_le_one hεp, abs_of_pos (by linarith [hxd.2])]
          linarith
        dsimp only [η]; rw [hρ_zero _ habs, mul_zero]
    · exact hηc_neg hxd
  have hηc_sm : ∀ n, ContDiff ℝ ∞ (ηc n) := fun n => by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hεp := hε_pos n
    by_cases hxd : x ∈ dom
    · exact (hη_sm n).contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxd) fun _ hy => hηc_pos hy)
    · have hopen : IsOpen (Set.Iio (ε n) ∪ Set.Ioi (2 * Real.pi - ε n)) :=
        isOpen_Iio.union isOpen_Ioi
      have hmem : x ∈ Set.Iio (ε n) ∪ Set.Ioi (2 * Real.pi - ε n) := by
        simp only [dom, Set.mem_Ioo, not_and_or, not_lt] at hxd
        exact hxd.imp (fun h1 => lt_of_le_of_lt h1 hεp)
          (fun h2 => (show 2 * Real.pi - ε n < 2 * Real.pi by linarith).trans_le h2)
      exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun y hy =>
          hηc_zero n y (hy.imp le_of_lt le_of_lt))
  have hηc_dom : ∀ n, tsupport (ηc n) ⊆ dom := fun n x hx => by
    have h : x ∈ Set.Icc (ε n) (2 * Real.pi - ε n) :=
      closure_minimal (fun y hy => by
        rw [Function.mem_support] at hy
        by_contra hnot
        simp only [Set.mem_Icc, not_and_or, not_le] at hnot
        exact hy (hηc_zero n y (hnot.imp le_of_lt le_of_lt))) isClosed_Icc hx
    have hp := hε_pos n
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hηc_01 : ∀ n x, 0 ≤ ηc n x ∧ ηc n x ≤ 1 := fun n x => by
    by_cases hxd : x ∈ dom
    · rw [hηc_pos hxd]; dsimp only [η]
      exact ⟨mul_nonneg (hρ_01 _).1 (hρ_01 _).1,
        mul_le_one₀ (hρ_01 _).2 (hρ_01 _).1 (hρ_01 _).2⟩
    · rw [hηc_neg hxd]; exact ⟨le_rfl, zero_le_one⟩
  have hηc_one : ∀ n x, 2 * ε n < x → x < 2 * Real.pi - 2 * ε n →
      ηc n x = 1 ∧ deriv (ηc n) x = 0 := fun n x h1 h2 => by
    have hp := hε_pos n
    have hev : ηc n =ᶠ[nhds x] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨h1, h2⟩) fun y hy => by
        have hyd : y ∈ dom := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        rw [hηc_pos hyd]; dsimp only [η]
        have ha : 2 ≤ |y / ε n| := ((lt_div_iff₀ hp).mpr hy.1).le.trans (le_abs_self _)
        have hb : 2 ≤ |(2 * Real.pi - y) / ε n| :=
          ((lt_div_iff₀ hp).mpr (by linarith [hy.2])).le.trans (le_abs_self _)
        rw [hρ_one _ ha, hρ_one _ hb, mul_one]
    exact ⟨hev.self_of_nhds, by rw [hev.deriv_eq, deriv_const]⟩
  have hdηc_bd : ∀ n, ∀ x ∈ dom, |deriv (ηc n) x| ≤ (2 * Cρ) / ε n := fun n x hxd => by
    have hp := hε_pos n
    have hev : ηc n =ᶠ[nhds x] η n :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxd) fun _ hy => hηc_pos hy
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (fun y => ρ (y / ε n)) (deriv ρ (x / ε n) * (1 / ε n)) x := by
      have hlin : HasDerivAt (fun y => y / ε n) (1 / ε n) x := by
        simpa [one_div] using (hasDerivAt_id x).div_const (ε n)
      exact ((hρ_sm.differentiable (by simp)).differentiableAt.hasDerivAt).comp x hlin
    have hd2 : HasDerivAt (fun y => ρ ((2 * Real.pi - y) / ε n))
        (deriv ρ ((2 * Real.pi - x) / ε n) * (-1 / ε n)) x := by
      have hlin : HasDerivAt (fun y => (2 * Real.pi - y) / ε n) (-1 / ε n) x := by
        simpa [neg_div] using ((hasDerivAt_id x).const_sub (2 * Real.pi)).div_const (ε n)
      exact ((hρ_sm.differentiable (by simp)).differentiableAt.hasDerivAt).comp x hlin
    have hdm : deriv (η n) x = deriv ρ (x / ε n) * (1 / ε n) * ρ ((2 * Real.pi - x) / ε n) +
        ρ (x / ε n) * (deriv ρ ((2 * Real.pi - x) / ε n) * (-1 / ε n)) := (hd1.mul hd2).deriv
    rw [hdm]
    have ha : |deriv ρ (x / ε n) * (1 / ε n) * ρ ((2 * Real.pi - x) / ε n)| ≤ Cρ / ε n := by
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hp), abs_of_nonneg (hρ_01 _).1]
      calc |deriv ρ (x / ε n)| * (1 / ε n) * ρ ((2 * Real.pi - x) / ε n)
          ≤ Cρ * (1 / ε n) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hdρ_bd _) (one_div_pos.mpr hp).le)
              (hρ_01 _).2 (hρ_01 _).1 (by positivity)
        _ = Cρ / ε n := by ring
    have hb : |ρ (x / ε n) * (deriv ρ ((2 * Real.pi - x) / ε n) * (-1 / ε n))| ≤ Cρ / ε n := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hρ_01 _).1,
          show |-1 / ε n| = 1 / ε n by rw [neg_div, abs_neg, abs_of_pos (one_div_pos.mpr hp)]]
      calc ρ (x / ε n) * (|deriv ρ ((2 * Real.pi - x) / ε n)| * (1 / ε n))
          ≤ 1 * (Cρ * (1 / ε n)) :=
            mul_le_mul (hρ_01 _).2
              (mul_le_mul_of_nonneg_right (hdρ_bd _) (one_div_pos.mpr hp).le)
              (by positivity) zero_le_one
        _ = Cρ / ε n := by ring
    have htri := abs_add_le
      (deriv ρ (x / ε n) * (1 / ε n) * ρ ((2 * Real.pi - x) / ε n))
      (ρ (x / ε n) * (deriv ρ ((2 * Real.pi - x) / ε n) * (-1 / ε n)))
    have hsum : Cρ / ε n + Cρ / ε n = (2 * Cρ) / ε n := by ring
    linarith
  have hid_n : ∀ n,
      (∫ x in dom, w x * (ηc n x * Real.cos (freq j * x))) =
        (∫ x in dom, g x * (ηc n x * (freq j * Real.sin (freq j * x)))) -
        (∫ x in dom, g x * (deriv (ηc n) x * Real.cos (freq j * x))) := fun n => by
    let φn : ℝ → ℝ := fun x => ηc n x * Real.cos (freq j * x)
    have hφn_sm : ContDiff ℝ ∞ φn := (hηc_sm n).mul (by fun_prop)
    have hφn_ts : tsupport φn ⊆ dom :=
      fun x hx => hηc_dom n (tsupport_mul_subset_left hx)
    have hφn_cs : HasCompactSupport φn :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (subset_closure.trans (hφn_ts.trans Set.Ioo_subset_Icc_self))
    have hdφn : ∀ x, deriv φn x =
        deriv (ηc n) x * Real.cos (freq j * x) -
        ηc n x * (freq j * Real.sin (freq j * x)) := fun x => by
      have h1 := ((hηc_sm n).differentiable (by simp)).differentiableAt.hasDerivAt (x := x)
      have hlin : HasDerivAt (fun y => freq j * y) (freq j) x := by
        simpa using (hasDerivAt_id x).const_mul (freq j)
      have hdm : deriv φn x = deriv (ηc n) x * Real.cos (freq j * x) +
          ηc n x * (-Real.sin (freq j * x) * freq j) := (h1.mul hlin.cos).deriv
      rw [hdm]; ring
    have hw_eq := hweak φn hφn_sm hφn_cs hφn_ts
    have hi1 : IntegrableOn (fun x => g x * (deriv (ηc n) x * Real.cos (freq j * x))) dom volume :=
      ((hg.mul (((hηc_sm n).continuous_deriv (by simp)).mul (by fun_prop))).continuousOn
        |>.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hi2 : IntegrableOn
        (fun x => g x * (ηc n x * (freq j * Real.sin (freq j * x)))) dom volume :=
      ((hg.mul ((hηc_sm n).continuous.mul (by fun_prop))).continuousOn
        |>.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hsplit : (∫ x in dom, g x * deriv φn x) =
        (∫ x in dom, g x * (deriv (ηc n) x * Real.cos (freq j * x))) -
        (∫ x in dom, g x * (ηc n x * (freq j * Real.sin (freq j * x)))) := by
      rw [← integral_sub hi1 hi2]
      refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun x _ => ?_
      rw [hdφn x]; ring
    rw [hsplit] at hw_eq; dsimp only [φn] at hw_eq; linarith
  have hpt_η : ∀ x ∈ dom, Tendsto (fun n => ηc n x) atTop (nhds 1) := fun x hx => by
    have hl : ∀ᶠ n in atTop, 2 * ε n < x :=
      (tendsto_order.mp (by simpa using hε_tend.const_mul 2 :
        Tendsto (fun n => 2 * ε n) atTop (nhds 0))).2 x hx.1
    have hr : ∀ᶠ n in atTop, x < 2 * Real.pi - 2 * ε n :=
      (tendsto_order.mp (by simpa using tendsto_const_nhds.sub (hε_tend.const_mul 2) :
        Tendsto (fun n => 2 * Real.pi - 2 * ε n) atTop (nhds (2 * Real.pi)))).1 x hx.2
    exact tendsto_const_nhds.congr'
      (by filter_upwards [hl, hr] with n h1 h2 using (hηc_one n x h1 h2).1.symm)
  have htL : Tendsto (fun n => ∫ x in dom, w x * (ηc n x * Real.cos (freq j * x)))
      atTop (nhds (∫ x in dom, w x * Real.cos (freq j * x))) :=
    tendsto_integral_of_dominated_convergence (fun x => ‖w x‖)
      (fun n => hw1.aestronglyMeasurable.mul
        (((hηc_sm n).continuous.mul (by fun_prop)).aestronglyMeasurable))
      hw1.norm
      (fun n => Eventually.of_forall fun x => by
        rw [norm_mul, norm_mul, Real.norm_eq_abs (ηc n x), abs_of_nonneg (hηc_01 n x).1,
            Real.norm_eq_abs (Real.cos _)]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (mul_le_one₀ (hηc_01 n x).2 (abs_nonneg _) (Real.abs_cos_le_one _)))
      ((ae_restrict_mem isOpen_Ioo.measurableSet).mono fun x hx => by
        simpa using ((hpt_η x hx).mul_const (Real.cos (freq j * x))).const_mul (w x))
  have htR1 : Tendsto
      (fun n => ∫ x in dom, g x * (ηc n x * (freq j * Real.sin (freq j * x))))
      atTop (nhds (freq j * ∫ x in dom, g x * Real.sin (freq j * x))) := by
    have h1 : Tendsto
        (fun n => ∫ x in dom, g x * (ηc n x * (freq j * Real.sin (freq j * x))))
        atTop (nhds (∫ x in dom, g x * (freq j * Real.sin (freq j * x)))) :=
      tendsto_integral_of_dominated_convergence (fun x => freq j * ‖g x‖)
        (fun n => (hg.mul ((hηc_sm n).continuous.mul (by fun_prop))).aestronglyMeasurable)
        (hg1.norm.const_mul _)
        (fun n => Eventually.of_forall fun x => by
          rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (ηc n x),
              abs_of_nonneg (hηc_01 n x).1, Real.norm_eq_abs (freq j),
              abs_of_pos (freq_pos j), Real.norm_eq_abs (Real.sin _)]
          calc ‖g x‖ * (ηc n x * (freq j * |Real.sin (freq j * x)|))
              ≤ ‖g x‖ * (1 * (freq j * 1)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (hηc_01 n x).2
                    (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (freq_pos j).le)
                    (mul_nonneg (freq_pos j).le (abs_nonneg _)) zero_le_one) (norm_nonneg _)
            _ = freq j * ‖g x‖ := by ring)
        ((ae_restrict_mem isOpen_Ioo.measurableSet).mono fun x hx => by
          simpa using ((hpt_η x hx).mul_const (freq j * Real.sin (freq j * x))).const_mul (g x))
    have heq : (∫ x in dom, g x * (freq j * Real.sin (freq j * x))) =
        freq j * ∫ x in dom, g x * Real.sin (freq j * x) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun x _ => (mul_left_comm _ _ _).symm
    rwa [heq] at h1
  have htR2 : Tendsto
      (fun n => ∫ x in dom, g x * (deriv (ηc n) x * Real.cos (freq j * x)))
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let ηg : ℝ := δ / (16 * (Cρ + 1))
    have hηg : 0 < ηg := by positivity
    obtain ⟨r₁, hr₁, hc1⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) ηg hηg
    obtain ⟨r₂, hr₂, hc2⟩ :=
      Metric.continuousAt_iff.mp (hg.continuousAt (x := 2 * Real.pi)) ηg hηg
    have hev_n : ∀ᶠ n in atTop, 2 * ε n < min r₁ r₂ :=
      (tendsto_order.mp (by simpa using hε_tend.const_mul 2 :
        Tendsto (fun n => 2 * ε n) atTop (nhds 0))).2 _ (lt_min hr₁ hr₂)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev_n
    refine ⟨N, fun n hn => ?_⟩
    have hrn : 2 * ε n < min r₁ r₂ := hN n hn
    have hp := hε_pos n
    let S : Set ℝ := Set.Ioc 0 (2 * ε n) ∪ Set.Ico (2 * Real.pi - 2 * ε n) (2 * Real.pi)
    have hS_sub : S ⊆ dom := fun x hx => by
      have hsmall := hε_small n
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      rcases hx with h | h
      · exact ⟨h.1, by linarith [h.2]⟩
      · exact ⟨by linarith [h.1], h.2⟩
    have hS_meas : MeasurableSet S := measurableSet_Ioc.union measurableSet_Ico
    have hS_vol : (volume S).toReal ≤ 4 * ε n := by
      have hv1 : volume (Set.Ioc 0 (2 * ε n)) = ENNReal.ofReal (2 * ε n) := by
        rw [Real.volume_Ioc, sub_zero]
      have hv2 : volume (Set.Ico (2 * Real.pi - 2 * ε n) (2 * Real.pi)) =
          ENNReal.ofReal (2 * ε n) := by
        rw [Real.volume_Ico, show 2 * Real.pi - (2 * Real.pi - 2 * ε n) = 2 * ε n by ring]
      have hle : volume S ≤ ENNReal.ofReal (4 * ε n) := by
        calc volume S ≤ volume (Set.Ioc 0 (2 * ε n)) +
              volume (Set.Ico (2 * Real.pi - 2 * ε n) (2 * Real.pi)) := measure_union_le _ _
          _ = ENNReal.ofReal (4 * ε n) := by
              rw [hv1, hv2, ← ENNReal.ofReal_add (by positivity) (by positivity),
                  show 2 * ε n + 2 * ε n = 4 * ε n by ring]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hfn_bd : ∀ x ∈ S,
        |g x * (deriv (ηc n) x * Real.cos (freq j * x))| ≤ ηg * ((2 * Cρ) / ε n) := by
      intro x hx
      have hgx : |g x| ≤ ηg := by
        rcases hx with h | h
        · have hd : dist x 0 < r₁ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos h.1]
            exact h.2.trans_lt (hrn.trans_le (min_le_left _ _))
          have := hc1 hd; rw [hg0, Real.dist_eq, sub_zero] at this; exact this.le
        · have hd : dist x (2 * Real.pi) < r₂ := by
            rw [Real.dist_eq, abs_of_neg (by linarith [h.2])]
            linarith [h.1, hrn.trans_le (min_le_right _ _)]
          have := hc2 hd; rw [hg2, Real.dist_eq, sub_zero] at this; exact this.le
      rw [abs_mul, abs_mul]
      calc |g x| * (|deriv (ηc n) x| * |Real.cos (freq j * x)|)
          ≤ ηg * (((2 * Cρ) / ε n) * 1) :=
            mul_le_mul hgx
              (mul_le_mul (hdηc_bd n x (hS_sub hx)) (Real.abs_cos_le_one _)
                (abs_nonneg _) (by positivity))
              (by positivity) hηg.le
        _ = ηg * ((2 * Cρ) / ε n) := by ring
    have hzero_off : ∀ x ∈ dom, x ∉ S →
        g x * (deriv (ηc n) x * Real.cos (freq j * x)) = 0 := fun x hxd hxS => by
      have h1 : 2 * ε n < x := by by_contra h; exact hxS (Or.inl ⟨hxd.1, not_lt.mp h⟩)
      have h2 : x < 2 * Real.pi - 2 * ε n := by
        by_contra h; exact hxS (Or.inr ⟨not_lt.mp h, hxd.2⟩)
      rw [(hηc_one n x h1 h2).2, zero_mul, mul_zero]
    have hint_f : IntegrableOn
        (fun x => |g x * (deriv (ηc n) x * Real.cos (freq j * x))|) dom volume :=
      (((hg.mul (((hηc_sm n).continuous_deriv (by simp)).mul (by fun_prop))).abs).continuousOn
        |>.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    let fn : ℝ → ℝ := fun x => |g x * (deriv (ηc n) x * Real.cos (freq j * x))|
    have heq_S : (∫ x in dom, fn x) = ∫ x in S, fn x :=
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume) (f := fn)
        isOpen_Ioo.measurableSet.nullMeasurableSet hS_sub
        (Eventually.of_forall fun x (hx : x ∈ dom \ S) => by
          dsimp only [fn]; rw [hzero_off x hx.1 hx.2, abs_zero])
    have hS_fin : volume S < ⊤ :=
      lt_of_le_of_lt (measure_mono hS_sub)
        (by rw [dom, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
    have habs : |∫ x in dom, g x * (deriv (ηc n) x * Real.cos (freq j * x))| ≤ δ / 2 := by
      calc |∫ x in dom, g x * (deriv (ηc n) x * Real.cos (freq j * x))|
          ≤ ∫ x in dom, |g x * (deriv (ηc n) x * Real.cos (freq j * x))| := by
            rw [← Real.norm_eq_abs]
            exact norm_integral_le_integral_norm
              (fun x => g x * (deriv (ηc n) x * Real.cos (freq j * x)))
        _ = ∫ x in S, |g x * (deriv (ηc n) x * Real.cos (freq j * x))| := heq_S
        _ ≤ ∫ _ in S, ηg * ((2 * Cρ) / ε n) :=
            setIntegral_mono_on (hint_f.mono_set hS_sub) (integrableOn_const hS_fin.ne)
              hS_meas hfn_bd
        _ = (volume S).toReal * (ηg * ((2 * Cρ) / ε n)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
        _ ≤ (4 * ε n) * (ηg * ((2 * Cρ) / ε n)) :=
            mul_le_mul_of_nonneg_right hS_vol (by positivity)
        _ = 8 * Cρ * ηg := by field_simp [hp.ne']; ring
        _ ≤ δ / 2 := by
            dsimp only [ηg]
            have hCp : 0 < Cρ + 1 := by linarith
            rw [show 8 * Cρ * (δ / (16 * (Cρ + 1))) = (δ / 2) * (Cρ / (Cρ + 1)) by
              field_simp [hCp.ne']; ring]
            exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) hCp.le)
    rw [Real.dist_eq, sub_zero]; linarith
  have htR : Tendsto
      (fun n => (∫ x in dom, g x * (ηc n x * (freq j * Real.sin (freq j * x)))) -
        ∫ x in dom, g x * (deriv (ηc n) x * Real.cos (freq j * x)))
      atTop (nhds (freq j * ∫ x in dom, g x * Real.sin (freq j * x))) := by
    simpa using htR1.sub htR2
  simp_rw [← hid_n] at htR
  exact tendsto_nhds_unique htL htR

/-- Finite Bessel inequality on `L²(0, 2π)` for the orthogonal family `cos(k_j x)`. -/
lemma bessel_cos {w : ℝ → ℝ} (hw : InL2 dom w) (N : ℕ) :
    (1 / Real.pi) * ∑ j ∈ Finset.range N, (∫ x in dom, w x * Real.cos (freq j * x)) ^ 2 ≤
      ∫ x in dom, (w x) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict dom) := finiteMeasure_dom
  let c : ℕ → ℝ := fun j => (1 / Real.pi) * ∫ x in dom, w x * Real.cos (freq j * x)
  let p : ℝ → ℝ := fun x => ∑ j ∈ Finset.range N, c j * Real.cos (freq j * x)
  have hcos_L2 : ∀ j, InL2 dom (fun x => Real.cos (freq j * x)) := fun j =>
    MemLp.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hpc : Continuous p := continuous_finsetSum _ fun j _ => by fun_prop
  have hp_L2 : InL2 dom p := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hpc.continuousOn : ContinuousOn p (Set.Icc 0 (2 * Real.pi)))
    exact MemLp.of_bound hpc.aestronglyMeasurable B
      ((ae_restrict_mem isOpen_Ioo.measurableSet).mono fun x hx => hB x ⟨hx.1.le, hx.2.le⟩)
  have hnn : 0 ≤ ∫ x in dom, (w x - p x) ^ 2 :=
    setIntegral_nonneg isOpen_Ioo.measurableSet fun _ _ => sq_nonneg _
  have hexp : (∫ x in dom, (w x - p x) ^ 2) =
      ((∫ x in dom, (w x) ^ 2) - 2 * ∫ x in dom, w x * p x) + ∫ x in dom, (p x) ^ 2 := by
    have hiw := hw.integrable_sq
    have hip := hp_L2.integrable_sq
    have hiwp := hw.integrable_mul hp_L2
    have hfn : (fun x => (w x - p x) ^ 2) =
        fun x => ((w x) ^ 2 - 2 * (w x * p x)) + (p x) ^ 2 := by ext x; ring
    have hiwp2 : IntegrableOn (fun x => 2 * (w x * p x)) dom volume := hiwp.const_mul 2
    have hi1 : IntegrableOn (fun x => (w x) ^ 2 - 2 * (w x * p x)) dom volume := hiw.sub hiwp2
    rw [hfn, integral_add hi1 hip, integral_sub hiw hiwp2, integral_const_mul]
  have hwp : (∫ x in dom, w x * p x) = Real.pi * ∑ j ∈ Finset.range N, (c j) ^ 2 := by
    have hfn : (fun x => w x * p x) =
        fun x => ∑ j ∈ Finset.range N, c j * (w x * Real.cos (freq j * x)) := by
      ext x; dsimp only [p]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hwi : ∀ j ∈ Finset.range N,
        IntegrableOn (fun x => c j * (w x * Real.cos (freq j * x))) dom volume := fun j _ =>
      (hw.integrable_mul (hcos_L2 j)).const_mul (c j)
    rw [hfn, integral_finsetSum (Finset.range N) hwi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]; dsimp only [c]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  have hpp : (∫ x in dom, (p x) ^ 2) = Real.pi * ∑ j ∈ Finset.range N, (c j) ^ 2 :=
    integral_sq_cos_sum c N
  have hpi_c : Real.pi * ∑ j ∈ Finset.range N, (c j) ^ 2 =
      (1 / Real.pi) * ∑ j ∈ Finset.range N, (∫ x in dom, w x * Real.cos (freq j * x)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [c]; field_simp [Real.pi_pos.ne']
  linarith

lemma not_exists_contTimeH1_ut :
    ¬ ∃ vt : ℝ → ℝ → ℝ, IsWeakTimeDeriv dom 1 uF vt ∧ ContTimeH1 dom 1 vt := by
  rintro ⟨vt, hvt_weak, dvt, hdvt_pair, hvt_ct, _⟩
  have : IsFiniteMeasure (volume.restrict dom) := finiteMeasure_dom
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hut_ct : ContTimeL2 dom 1 utF :=
    contTimeL2_add contTimeH2_uF.2.2.2 contTimeH1_a5.choose_spec.2.1
  have hut_weak : IsWeakTimeDeriv dom 1 uF utF := satisfiesPDE_uF.1
  have heq_half : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ dom →
      (∫ x in dom, vt x (1 / 2) * φ x) = ∫ x in dom, utF x (1 / 2) * φ x := by
    intro φ hφ hcs hs
    let h : ℝ → ℝ := fun t => (∫ x in dom, vt x t * φ x) - ∫ x in dom, utF x t * φ x
    have hh : ContinuousOn h (Set.Icc 0 1) :=
      (continuousOn_pairing hvt_ct hφ).sub (continuousOn_pairing hut_ct hφ)
    have h0 : h (1 / 2) = 0 := eq_zero_at_half_of_test hh fun ψ hψ hψcs hψs => by
      have h1 := hvt_weak φ ψ hφ hcs hs hψ hψcs hψs
      have h2 := hut_weak φ ψ hφ hcs hs hψ hψcs hψs
      have hint1 : IntegrableOn (fun t => (∫ x in dom, vt x t * φ x) * ψ t)
          (Set.Ioo (0 : ℝ) 1) volume :=
        (((continuousOn_pairing hvt_ct hφ).mul hψ.continuous.continuousOn).integrableOn_compact
          isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      have hint2 : IntegrableOn (fun t => (∫ x in dom, utF x t * φ x) * ψ t)
          (Set.Ioo (0 : ℝ) 1) volume :=
        (((continuousOn_pairing hut_ct hφ).mul hψ.continuous.continuousOn).integrableOn_compact
          isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      have hsub : (∫ t in Set.Ioo (0 : ℝ) 1, h t * ψ t) =
          (∫ t in Set.Ioo (0 : ℝ) 1, (∫ x in dom, vt x t * φ x) * ψ t) -
          (∫ t in Set.Ioo (0 : ℝ) 1, (∫ x in dom, utF x t * φ x) * ψ t) := by
        rw [← integral_sub hint1 hint2]
        exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun t _ => sub_mul _ _ (ψ t)
      rw [hsub]; linarith
    dsimp only [h] at h0; linarith
  let g : ℝ → ℝ := fun x => uxxF x (1 / 2)
  let w : ℝ → ℝ := fun x => dvt x (1 / 2)
  have hut_eq_g : ∀ x, utF x (1 / 2) = g x := fun x => by
    have ha50 : a5 x (1 / 2) = 0 := by
      unfold a5
      have hz : ∀ j, amp j * pulse j (1 / 2) * Real.sin (freq j * x) = 0 := fun j => by
        rw [pulse_eq_zero_of_ge (tR_lt_half j).le, mul_zero, zero_mul]
      simp only [hz, tsum_zero]
    unfold utF; rw [ha50, add_zero]
  have hweak_g : IsWeakDeriv dom g w := by
    intro φ hφ hcs hs
    have hd_sm : ContDiff ℝ ∞ (deriv φ) :=
      ((contDiff_succ_iff_deriv (n := ∞)).mp (by simpa using hφ)).2.2
    have hd_ts : tsupport (deriv φ) ⊆ dom := fun x hx => hs (tsupport_deriv_subset hx)
    have hd_cs : HasCompactSupport (deriv φ) := hcs.deriv
    have h1 := (hdvt_pair (1 / 2) hhalf).2.2 φ hφ hcs hs
    have h2 := heq_half (deriv φ) hd_sm hd_cs hd_ts
    simp_rw [hut_eq_g] at h2
    dsimp only [w]; linarith
  have hs4 := summable_pow_succ (r := 1 / 4) (by norm_num) (by norm_num)
  have hgb : ∀ j x, |-(mode j (1 / 2) * (freq j) ^ 2 * Real.sin (freq j * x))| ≤
      (1 / 4 : ℝ) ^ (j + 1) := fun j x => by
    rw [abs_neg, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
      (mode_mul_pow_le j (by norm_num)).2.2
  have hg_cont : Continuous g := continuous_tsum_of_bound (fun j => by fun_prop) hs4 hgb
  have hg0 : g 0 = 0 := by simp [g, uxxF]
  have hg2 : g (2 * Real.pi) = 0 := by
    simp only [g, uxxF]
    have hz : ∀ j, Real.sin (freq j * (2 * Real.pi)) = 0 := fun j => by
      rw [freq_eq_nat j,
          show ((4 ^ (j + 1) : ℕ) : ℝ) * (2 * Real.pi) =
            0 + ((4 ^ (j + 1) : ℕ) : ℤ) * (2 * Real.pi) by push_cast; ring,
          Real.sin_add_int_mul_two_pi, Real.sin_zero]
    simp [hz]
  have hg_sin : ∀ j : ℕ,
      (∫ x in dom, g x * Real.sin (freq j * x)) =
        -Real.pi * (mode j (1 / 2) * (freq j) ^ 2) := fun j => by
    have htend : Tendsto
        (fun N => ∫ x in dom,
          (∑ i ∈ Finset.range N, -(mode i (1 / 2) * (freq i) ^ 2 * Real.sin (freq i * x))) *
            Real.sin (freq j * x))
        atTop (nhds (∫ x in dom, g x * Real.sin (freq j * x))) :=
      tendsto_integral_of_dominated_convergence (fun _ => ∑' i, (1 / 4 : ℝ) ^ (i + 1))
        (fun N => ((continuous_finsetSum _ fun i _ =>
          (by fun_prop : Continuous _)).mul (by fun_prop)).aestronglyMeasurable)
        (integrable_const _)
        (fun N => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
            ((Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun i _ => hgb i x).trans
                (hs4.sum_le_tsum _ fun _ _ => by positivity))))
        (Eventually.of_forall fun x =>
          (Summable.of_norm_bounded
            (f := fun i => -(mode i (1 / 2) * (freq i) ^ 2 * Real.sin (freq i * x)))
            hs4 fun i => by rw [Real.norm_eq_abs]; exact hgb i x).hasSum.tendsto_sum_nat.mul_const _)
    have hev : ∀ᶠ N in atTop,
        (∫ x in dom,
          (∑ i ∈ Finset.range N, -(mode i (1 / 2) * (freq i) ^ 2 * Real.sin (freq i * x))) *
            Real.sin (freq j * x)) =
          -Real.pi * (mode j (1 / 2) * (freq j) ^ 2) := by
      refine eventually_atTop.mpr ⟨j + 1, fun N hN => ?_⟩
      simp_rw [Finset.sum_mul]
      have hsi : ∀ i ∈ Finset.range N,
          IntegrableOn (fun x => -(mode i (1 / 2) * (freq i) ^ 2 * Real.sin (freq i * x)) *
            Real.sin (freq j * x)) dom volume := fun i _ =>
        (((by fun_prop : Continuous _).continuousOn).integrableOn_compact isCompact_Icc).mono_set
          Set.Ioo_subset_Icc_self
      rw [integral_finsetSum (Finset.range N) hsi]
      have hterm : ∀ i,
          (∫ x in dom, -(mode i (1 / 2) * (freq i) ^ 2 * Real.sin (freq i * x)) *
              Real.sin (freq j * x)) =
            if i = j then -Real.pi * (mode j (1 / 2) * (freq j) ^ 2) else 0 := fun i => by
        have hfn : (fun x => -(mode i (1 / 2) * (freq i) ^ 2 * Real.sin (freq i * x)) *
              Real.sin (freq j * x)) =
            fun x => (-(mode i (1 / 2) * (freq i) ^ 2)) *
              (Real.sin (freq i * x) * Real.sin (freq j * x)) := by ext x; ring
        rw [hfn, integral_const_mul, freq_eq_nat i, freq_eq_nat j,
            integral_sin_mul_sin (by positivity) (by positivity)]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl]; ring
        · rw [if_neg (fun h => hij (freq_nat_inj h)), if_neg hij, mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' (Finset.range N) j, if_pos (Finset.mem_range.mpr hN)]
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  have hw_L2 : InL2 dom w := (hdvt_pair (1 / 2) hhalf).2.1
  let κ : ℝ := Real.pi * (Real.exp (-2) / 4) ^ 2
  have hκ : 0 < κ := by positivity
  have hharm_bound : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1)) ≤ (∫ x in dom, (w x) ^ 2) / κ := fun N => by
    have hb := bessel_cos hw_L2 N
    have hsum_ge : κ * (∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1))) ≤
        (1 / Real.pi) * ∑ j ∈ Finset.range N, (∫ x in dom, w x * Real.cos (freq j * x)) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [weakDeriv_cos_pairing hg_cont hg0 hg2 hw_L2 hweak_g j, hg_sin j]
      have hsq : (1 / Real.pi) * (freq j * (-Real.pi * (mode j (1 / 2) * (freq j) ^ 2))) ^ 2 =
          Real.pi * (mode j (1 / 2) * (freq j) ^ 3) ^ 2 := by
        field_simp [Real.pi_pos.ne']
      rw [hsq]
      have hlow := mul_le_mul_of_nonneg_left (mode_half_lower j) Real.pi_pos.le
      dsimp only [κ]; linarith
    rw [le_div_iff₀ hκ]; linarith
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop
    ((∫ x in dom, (w x) ^ 2) / κ + 1)).exists
  linarith [hharm_bound N]

/-- Disproof of `OMA.S_mo_437108.main`: `u(x, t) = ∑_{j ≥ 0} mode_j(t) sin(4^(j+1) x)` solves the
uniformly parabolic 1D heat equation `∂_t u = ∂_x² u + a₅` on `(0, 2π) × [0, 1]` with
`u ∈ C([0, 1]; H²(0, 2π)) ∩ L²(0, 1; H³(0, 2π))` and `a₁ = 1, a₂ = a₃ = a₄ = 0, a₅ ∈ C([0, 1]; H¹)`,
yet no representative of `∂_t u` belongs to `C([0, 1]; H¹(0, 2π))` (failing at `t = 1/2`). -/
theorem disproof : ¬ (type_of% @OMA.S_mo_437108.main) := fun hmain =>
  not_exists_contTimeH1_ut
    (hmain dom 1 isBoundedDomain_dom zero_lt_one uF uxF uxxF utF a1 a0 a0 a0 a5
      contTimeH2_uF inL2TimeH3_uF
      (contTimeH1_const 1) (contTimeH1_const 0) (contTimeH1_const 0) (contTimeH1_const 0)
      contTimeH1_a5 satisfiesPDE_uF)

end MO437108Proof

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437108.main) := MO437108Proof.disproof
