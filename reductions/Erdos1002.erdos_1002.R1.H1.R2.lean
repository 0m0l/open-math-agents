import OMAReductions.R_Erdos1002_erdos_1002_R1
import Mathlib

open Filter Finset MeasureTheory ProbabilityTheory Set BigOperators
open scoped Topology ENNReal NNReal Real

namespace OMA.R_Erdos1002_erdos_1002_R1_H1_R2

def H1 : Prop := let ca : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x)); let cd : ℝ → ℕ → ℕ := fun α j => ⌊1 / ca α j⌋₊; let rn : ℝ → ℕ → ℕ → ℕ := fun α n => Nat.rec n (fun j k => ⌊(k : ℝ) * ca α j⌋₊); let ru : ℝ → ℕ → ℕ → ℝ := fun α n j => Int.fract (Nat.cast (rn α n j) * ca α j); let rt : ℝ → ℕ → ℕ → ℝ := fun α n j => (1 / 2 : ℝ) * (ru α n j / ca α j) * (1 - ru α n j) - ru α n j / 2; let rL : ℕ → ℕ := fun n => Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ (3 / 4 : ℝ))); ∀ {η₀ δ ε_max : ℝ}, 0 < η₀ → 0 < δ → 0 < ε_max → ∃ (M : ℕ) (ε : ℝ), 1 ≤ M ∧ 0 < ε ∧ ε < 1 / 2 ∧ ε < ε_max ∧ ∀ᶠ n : ℕ in atTop, (volume.restrict (Ioo (0 : ℝ) 1)).real {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ η₀ < |(1 / Real.log (n : ℝ)) * ∑ j ∈ Finset.range (rL n), (-1 : ℝ) ^ j * (if M < cd α j ∧ (cd α j : ℝ) ≤ ε * Real.log (n : ℝ) then rt α n j else 0)|} < δ

def H2 : Prop := let ca : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x)); let cd : ℝ → ℕ → ℕ := fun α j => ⌊1 / ca α j⌋₊; let rn : ℝ → ℕ → ℕ → ℕ := fun α n => Nat.rec n (fun j k => ⌊(k : ℝ) * ca α j⌋₊); let ru : ℝ → ℕ → ℕ → ℝ := fun α n j => Int.fract (Nat.cast (rn α n j) * ca α j); let rt : ℝ → ℕ → ℕ → ℝ := fun α n j => (1 / 2 : ℝ) * (ru α n j / ca α j) * (1 - ru α n j) - ru α n j / 2; let rL : ℕ → ℕ := fun n => Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ (3 / 4 : ℝ))); ∀ {M : ℕ}, 1 ≤ M → ∀ {η₀ δ : ℝ}, 0 < η₀ → 0 < δ → ∀ᶠ n : ℕ in atTop, (volume.restrict (Ioo (0 : ℝ) 1)).real {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ η₀ < |(1 / Real.log (n : ℝ)) * ∑ j ∈ Finset.range (rL n), (-1 : ℝ) ^ j * (if cd α j ≤ M then rt α n j else 0)|} < δ

def H3 : Prop := let ca : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x)); let cd : ℝ → ℕ → ℕ := fun α j => ⌊1 / ca α j⌋₊; let rn : ℝ → ℕ → ℕ → ℕ := fun α n => Nat.rec n (fun j k => ⌊(k : ℝ) * ca α j⌋₊); let ru : ℝ → ℕ → ℕ → ℝ := fun α n j => Int.fract (Nat.cast (rn α n j) * ca α j); let rt : ℝ → ℕ → ℕ → ℝ := fun α n j => (1 / 2 : ℝ) * (ru α n j / ca α j) * (1 - ru α n j) - ru α n j / 2; let rL : ℕ → ℕ := fun n => Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ (3 / 4 : ℝ))); let rHi : ℕ → ℕ := fun n => Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) + (Real.log (n : ℝ)) ^ (3 / 4 : ℝ))); let ss : ℝ → ℕ → ℝ := fun α n => ∑ k ∈ Finset.Icc (1 : ℕ) n, ((1 : ℝ) / 2 - Int.fract (α * k)); ∀ {η : ℝ}, 0 < η → Tendsto (fun n : ℕ => (volume.restrict (Ioo (0 : ℝ) 1)).real {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ η < (1 / Real.log (n : ℝ)) * |(∑ j ∈ Finset.Ioc (rL n) (rHi n), (-1 : ℝ) ^ j * rt α n j) + (-1 : ℝ) ^ (rHi n + 1) * ss (ca α (rHi n + 1)) (rn α n (rHi n + 1))|}) atTop (𝓝 0)

def H4 : Prop := let ca : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x)); let cd : ℝ → ℕ → ℕ := fun α j => ⌊1 / ca α j⌋₊; let rn : ℝ → ℕ → ℕ → ℕ := fun α n => Nat.rec n (fun j k => ⌊(k : ℝ) * ca α j⌋₊); let ru : ℝ → ℕ → ℕ → ℝ := fun α n j => Int.fract (Nat.cast (rn α n j) * ca α j); let rt : ℝ → ℕ → ℕ → ℝ := fun α n j => (1 / 2 : ℝ) * (ru α n j / ca α j) * (1 - ru α n j) - ru α n j / 2; let rL : ℕ → ℕ := fun n => Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ (3 / 4 : ℝ))); let ec : ℤ → ℝ → ℂ := fun k u => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)); ∀ {t ε δ : ℝ}, 0 < ε → ε < 1 / 2 → 0 < δ → ∀ᶠ n : ℕ in atTop, ‖(∫ α in Ioo (0 : ℝ) 1, ec 1 ((t / (2 * Real.pi * Real.log (n : ℝ))) * ∑ j ∈ Finset.range (rL n), (-1 : ℝ) ^ j * (if ε * Real.log (n : ℝ) < (cd α j : ℝ) then rt α n j else 0))) - Complex.exp (-((|t| : ℝ) : ℂ) / (2 * Real.pi))‖ < t ^ 2 * ε + δ

lemma integral_exp_neg_mul_Ioi {c : ℂ} (hc : 0 < c.re) :
    ∫ x in Ioi (0 : ℝ), Complex.exp (-c * (x : ℂ)) = c⁻¹ := by
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  let F : ℝ → ℂ := fun x => -c⁻¹ * Complex.exp (-c * (x : ℂ))
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (Complex.exp (-c * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => -c * (y : ℂ)) (-c) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-c)
    have h2 := (Complex.hasDerivAt_exp (-c * (x : ℂ))).comp x h1
    have h3 := h2.const_mul (-c⁻¹)
    have hEq : -c⁻¹ * (Complex.exp (-c * (x : ℂ)) * -c) = Complex.exp (-c * (x : ℂ)) := by
      rw [show -c⁻¹ * (Complex.exp (-c * (x : ℂ)) * -c) = (c⁻¹ * c) * Complex.exp (-c * (x : ℂ)) by ring,
          inv_mul_cancel₀ hc0, one_mul]
    rwa [hEq] at h3
  have htend : Tendsto F atTop (𝓝 0) := by
    have hnorm : Tendsto (fun x : ℝ => ‖F x‖) atTop (𝓝 0) := by
      have heq : (fun x : ℝ => ‖F x‖) = fun x : ℝ => ‖c⁻¹‖ * Real.exp (-c.re * x) := by
        funext x
        simp [F, Complex.norm_exp, neg_mul]
      rw [heq]
      have hlin : Tendsto (fun x : ℝ => -c.re * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul ‖c⁻¹‖
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hint : IntegrableOn (fun x : ℝ => Complex.exp (-c * (x : ℂ))) (Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (a := -c.re) (by linarith) 0).mono' ?_ ?_
    · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      simp [Complex.norm_exp, neg_mul]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa [F] using hftc
lemma integral_exp_neg_real_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-a * x) = 1 / a := by
  have h := integral_exp_neg_mul_Ioi (c := (a : ℂ)) (by simpa using ha)
  have hre := congrArg Complex.re h
  have hintc : IntegrableOn (fun x : ℝ => Complex.exp (-(a : ℂ) * ↑x)) (Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0).mono' (by fun_prop) ?_
    exact Eventually.of_forall fun x => by simp [Complex.norm_exp, neg_mul]
  have h1 : (∫ x in Ioi (0 : ℝ), Complex.exp (-(a : ℂ) * ↑x)).re =
      ∫ x in Ioi (0 : ℝ), (Complex.exp (-(a : ℂ) * ↑x)).re :=
    (integral_re hintc).symm
  rw [h1] at hre
  simpa [Complex.exp_re, neg_mul, one_div] using hre
lemma integral_mul_exp_neg_Ioi {u : ℝ} (hu : 0 < u) :
    ∫ s in Ioi (0 : ℝ), s * Real.exp (-s * u) = 1 / u ^ 2 := by
  let F : ℝ → ℝ := fun s => -((s / u + 1 / u ^ 2) * Real.exp (-u * s))
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F (s * Real.exp (-s * u)) s := by
    intro s _
    have ha : HasDerivAt (fun x : ℝ => x / u + 1 / u ^ 2) (1 / u) s := by
      simpa using ((hasDerivAt_id s).div_const u).add_const (1 / u ^ 2)
    have hb : HasDerivAt (fun x : ℝ => Real.exp (-u * x)) (-u * Real.exp (-u * s)) s := by
      have hlin : HasDerivAt (fun x : ℝ => -u * x) (-u) s := by
        simpa using (hasDerivAt_id s).const_mul (-u)
      have hcomp := (Real.hasDerivAt_exp (-u * s)).comp s hlin
      rw [show Real.exp (-u * s) * -u = -u * Real.exp (-u * s) by ring] at hcomp
      exact hcomp
    have hmul := (ha.mul hb).neg
    have hEq : -((1 / u) * Real.exp (-u * s) + (s / u + 1 / u ^ 2) * (-u * Real.exp (-u * s))) =
        s * Real.exp (-s * u) := by
      rw [show -u * s = -s * u by ring]
      have hu0 : u ≠ 0 := hu.ne'
      calc -((1 / u) * Real.exp (-s * u) + (s / u + 1 / u ^ 2) * (-u * Real.exp (-s * u)))
          = ((s / u) * u + ((1 / u ^ 2) * u - 1 / u)) * Real.exp (-s * u) := by ring
        _ = (s + 0) * Real.exp (-s * u) := by field_simp [hu0]; ring
        _ = s * Real.exp (-s * u) := by ring
    rwa [hEq] at hmul
  have ht : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => (u * s) * Real.exp (-(u * s))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun y : ℝ => y ^ 1 * Real.exp (-y)) atTop (𝓝 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h0' : Tendsto (fun y : ℝ => y * Real.exp (-y)) atTop (𝓝 0) := by simpa using h0
      exact h0'.comp (Tendsto.const_mul_atTop hu tendsto_id)
    have h1' : Tendsto (fun s : ℝ => s * Real.exp (-u * s)) atTop (𝓝 0) := by
      have h := h1.const_mul u⁻¹
      have hfeq : (fun s : ℝ => u⁻¹ * ((u * s) * Real.exp (-(u * s)))) =
          fun s : ℝ => s * Real.exp (-u * s) := by
        funext s; rw [show -(u * s) = -u * s by ring]; field_simp [hu.ne']
      rw [hfeq] at h; simpa using h
    have h2 : Tendsto (fun s : ℝ => Real.exp (-u * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
    have h3 := ((h1'.div_const u).add (h2.div_const (u ^ 2))).neg
    have hfun : (fun s : ℝ => -((s * Real.exp (-u * s)) / u + Real.exp (-u * s) / u ^ 2)) = F := by
      funext s; dsimp [F]; ring
    rw [hfun] at h3
    simpa using h3
  have hint : IntegrableOn (fun s : ℝ => s * Real.exp (-s * u)) (Ioi 0) volume := by
    have hnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ s * Real.exp (-s * u) := fun s hs => by
      have : 0 ≤ s := le_of_lt hs; positivity
    exact integrableOn_Ioi_deriv_of_nonneg (Continuous.continuousWithinAt (by fun_prop))
      (fun s hs => hd s (le_of_lt hs.out)) hnn ht
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint ht
  simpa [F, zero_div, zero_add, Real.exp_zero, mul_one, neg_neg] using hftc
lemma fourier_exp_neg_abs {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    FourierTransform.fourier (fun x : ℝ => Complex.exp (-(a : ℂ) * |(x : ℝ)|)) ξ =
      ((2 * a / (a ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) := by
  have hint_real : Integrable (fun x : ℝ => Real.exp (-a * |x|)) volume := by
    have hpos : IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Ioi 0) volume :=
      hpos.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
    have h2 : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Iio 0) volume := by
      have hneg := h1.comp_neg
      simpa [abs_neg] using hneg
    have h3 : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Iic 0) volume :=
      h2.congr_set_ae Iio_ae_eq_Iic.symm
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact h3.union h1
  have hint : Integrable (fun x : ℝ => Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑ξ) *
      Complex.exp (-(a : ℂ) * |x|)) volume := by
    refine hint_real.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-2 * ↑Real.pi * Complex.I * ↑x * ↑ξ : ℂ).re = 0 := by simp
    have hre2 : (-(a : ℂ) * |x| : ℂ).re = -a * |x| := by simp
    rw [hre1, hre2, Real.exp_zero, one_mul]
  have hdef : FourierTransform.fourier (fun x : ℝ => Complex.exp (-(a : ℂ) * |(x : ℝ)|)) ξ =
      ∫ x : ℝ, Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑ξ) *
        Complex.exp (-(a : ℂ) * |x|) := by
    rw [Real.fourier_eq]
    congr 1; funext x
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; ring
  have hsplit : (∫ x : ℝ, Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑ξ) *
      Complex.exp (-(a : ℂ) * |x|)) =
      (∫ x in Ioi (0 : ℝ), Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑ξ) *
        Complex.exp (-(a : ℂ) * |x|)) +
      (∫ x in Iic (0 : ℝ), Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑ξ) *
        Complex.exp (-(a : ℂ) * |x|)) := by
    have h := MeasureTheory.integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint
    rw [Set.compl_Ioi] at h
    exact h.symm
  have h1 : (∫ x in Ioi (0 : ℝ), Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑ξ) *
      Complex.exp (-(a : ℂ) * |x|)) = ((a : ℂ) + 2 * ↑Real.pi * ↑ξ * Complex.I)⁻¹ := by
    have hcongr : EqOn
        (fun x : ℝ => Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑ξ) * Complex.exp (-(a : ℂ) * |x|))
        (fun x : ℝ => Complex.exp (-((a : ℂ) + 2 * ↑Real.pi * ↑ξ * Complex.I) * (x : ℂ)))
        (Ioi 0) := by
      intro x hx
      dsimp only
      rw [abs_of_pos hx.out, ← Complex.exp_add]
      congr 1; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    exact integral_exp_neg_mul_Ioi (by simp; linarith)
  have h2 : (∫ x in Iic (0 : ℝ), Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑ξ) *
      Complex.exp (-(a : ℂ) * |x|)) = ((a : ℂ) - 2 * ↑Real.pi * ↑ξ * Complex.I)⁻¹ := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
    have hsub := integral_comp_neg_Ioi (0 : ℝ)
      (fun x : ℝ => Complex.exp (-2 * ↑Real.pi * Complex.I * ↑x * ↑ξ) * Complex.exp (-(a : ℂ) * |x|))
    simp only [neg_zero] at hsub
    rw [setIntegral_congr_set Iio_ae_eq_Iic, ← hsub]
    have hcongr : EqOn
        (fun x : ℝ => Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(-x) * ↑ξ) * Complex.exp (-(a : ℂ) * |-x|))
        (fun x : ℝ => Complex.exp (-((a : ℂ) - 2 * ↑Real.pi * ↑ξ * Complex.I) * (x : ℂ)))
        (Ioi 0) := by
      intro x hx
      dsimp only
      rw [abs_neg, abs_of_pos hx.out, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    exact integral_exp_neg_mul_Ioi (by simp; linarith)
  rw [hdef, hsplit, h1, h2]
  have hp : (a : ℂ) + 2 * ↑Real.pi * ↑ξ * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hm : (a : ℂ) - 2 * ↑Real.pi * ↑ξ * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hprod : ((a : ℂ) + 2 * ↑Real.pi * ↑ξ * Complex.I) *
      ((a : ℂ) - 2 * ↑Real.pi * ↑ξ * Complex.I) =
      (a : ℂ) ^ 2 + (2 * ↑Real.pi * ↑ξ) ^ 2 := by
    have : Complex.I ^ 2 = -1 := Complex.I_sq
    calc ((a : ℂ) + 2 * ↑Real.pi * ↑ξ * Complex.I) * ((a : ℂ) - 2 * ↑Real.pi * ↑ξ * Complex.I)
        = (a : ℂ) ^ 2 - (2 * ↑Real.pi * ↑ξ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (a : ℂ) ^ 2 + (2 * ↑Real.pi * ↑ξ) ^ 2 := by rw [this]; ring
  have hsum : ((a : ℂ) + 2 * ↑Real.pi * ↑ξ * Complex.I)⁻¹ +
      ((a : ℂ) - 2 * ↑Real.pi * ↑ξ * Complex.I)⁻¹ =
      (2 * (a : ℂ)) / ((a : ℂ) ^ 2 + (2 * ↑Real.pi * ↑ξ) ^ 2) := by
    rw [inv_add_inv hp hm, hprod]; congr 1; ring
  rw [hsum]; push_cast; rfl
theorem charFun_cauchyMeasure_zero {γ : ℝ≥0} (hγ : 0 < γ) (t : ℝ) :
    charFun (ProbabilityTheory.cauchyMeasure 0 γ) t = Complex.exp (-(γ : ℝ) * |t|) := by
  have hγr : (0 : ℝ) < γ := hγ
  let a : ℝ := 2 * Real.pi * (γ : ℝ)
  have ha : 0 < a := by positivity
  let f : ℝ → ℂ := fun x => Complex.exp (-(a : ℂ) * |x|)
  have hfc : Continuous f := by fun_prop
  have hfi : Integrable f volume := by
    have hpos : IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Ioi 0) volume :=
      hpos.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
    have h2 : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Iic 0) volume :=
      (by simpa [abs_neg] using h1.comp_neg : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Iio 0) volume).congr_set_ae
        Iio_ae_eq_Iic.symm
    have hreal : Integrable (fun x : ℝ => Real.exp (-a * |x|)) volume := by
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
      exact h2.union h1
    refine hreal.mono' hfc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    simp [f, Complex.norm_exp]
  have hff_eq : FourierTransform.fourier f =
      fun ξ : ℝ => ((cauchyPDFReal 0 γ ξ : ℝ) : ℂ) := by
    funext ξ
    rw [fourier_exp_neg_abs ha ξ, cauchyPDFReal_def]
    congr 1
    dsimp [a]
    simp only [sub_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hden : ξ ^ 2 + (γ : ℝ) ^ 2 ≠ 0 := by positivity
    have hden2 : (2 * Real.pi * (γ : ℝ)) ^ 2 + (2 * Real.pi * ξ) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, hden, hden2]
    ring
  have hmeas : cauchyMeasure 0 γ =
      volume.withDensity (fun x => ENNReal.ofReal (cauchyPDFReal 0 γ x)) := by
    rw [cauchyMeasure, if_neg hγ.ne']
    rfl
  have hpdf : Integrable (cauchyPDFReal 0 γ) volume := by
    have : IsProbabilityMeasure (cauchyMeasure 0 γ) := inferInstance
    have hcont : Continuous (cauchyPDFReal 0 γ) := by
      have : cauchyPDFReal 0 γ = fun x : ℝ => Real.pi⁻¹ * (γ : ℝ) * ((x - 0) ^ 2 + (γ : ℝ) ^ 2)⁻¹ := by
        funext x; rw [cauchyPDFReal_def]
      rw [this]
      exact continuous_const.mul ((by fun_prop : Continuous fun x : ℝ => (x - 0) ^ 2 + (γ : ℝ) ^ 2).inv₀ (fun x => by positivity))
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by
      rw [cauchyPDFReal_def]; positivity)]
    have h := measure_lt_top (cauchyMeasure 0 γ) Set.univ
    rw [hmeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h
  have hffi : Integrable (FourierTransform.fourier f) volume := by
    rw [hff_eq]; exact hpdf.ofReal
  have hinv := hfi.fourierInv_fourier_eq hffi (hfc.continuousAt (x := t / (2 * Real.pi)))
  rw [hff_eq] at hinv
  rw [charFun_apply_real]
  rw [hmeas, integral_withDensity_eq_integral_toReal_smul
    (by simp only [cauchyPDFReal_def]; fun_prop : Measurable (fun x => ENNReal.ofReal (cauchyPDFReal 0 γ x)))
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hstep : (∫ x : ℝ, (ENNReal.ofReal (cauchyPDFReal 0 γ x)).toReal •
      Complex.exp (↑t * ↑x * Complex.I)) =
      FourierTransformInv.fourierInv (fun ξ : ℝ => ((cauchyPDFReal 0 γ ξ : ℝ) : ℂ)) (t / (2 * Real.pi)) := by
    rw [Real.fourierInv_eq]
    congr 1; funext x
    rw [ENNReal.toReal_ofReal (by rw [cauchyPDFReal_def]; positivity), Complex.real_smul,
        Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
        mul_comm]
    congr 2; push_cast
    field_simp [Real.pi_ne_zero]
  rw [hstep, hinv]
  dsimp [f, a]
  congr 1
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]
  push_cast
  field_simp [Real.pi_ne_zero]
lemma inv_sq_add_one_integrable_and_integral :
    IntegrableOn (fun s : ℝ => 1 / (s ^ 2 + 1)) (Ioi 0) volume ∧
    ∫ s in Ioi (0 : ℝ), (1 / (s ^ 2 + 1) : ℝ) = Real.pi / 2 := by
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt Real.arctan (1 / (s ^ 2 + 1)) s := by
    intro s _
    simpa [add_comm] using Real.hasDerivAt_arctan s
  have hnn : ∀ s ∈ Ici (0 : ℝ), 0 ≤ (1 / (s ^ 2 + 1) : ℝ) := fun s _ => by positivity
  have ht : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hint : IntegrableOn (fun s : ℝ => 1 / (s ^ 2 + 1)) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg Real.continuous_arctan.continuousWithinAt
      (fun s hs => hd s (le_of_lt hs.out)) (fun s _ => by positivity) ht
  have heq : ∫ s in Ioi (0 : ℝ), (1 / (s ^ 2 + 1) : ℝ) = Real.pi / 2 := by
    simpa [Real.arctan_zero] using integral_Ioi_of_hasDerivAt_of_tendsto' hd hint ht
  exact ⟨hint, heq⟩
theorem integral_one_sub_cos_div_sq (t : ℝ) :
    ∫ y in Ioi (0 : ℝ), (1 - Real.cos (t * y)) / y ^ 2 = Real.pi / 2 * |t| := by
  have ⟨hinv_int, hinv_eq⟩ := inv_sq_add_one_integrable_and_integral
  have hbase : ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) / u ^ 2 = Real.pi / 2 := by
    have hinner : ∀ u : ℝ, 0 < u →
        (1 - Real.cos u) / u ^ 2 = ∫ s in Ioi (0 : ℝ), s * (1 - Real.cos u) * Real.exp (-s * u) := by
      intro u hu
      have hmul : ∫ s in Ioi (0 : ℝ), s * (1 - Real.cos u) * Real.exp (-s * u) =
          (1 - Real.cos u) * ∫ s in Ioi (0 : ℝ), s * Real.exp (-s * u) := by
        rw [← integral_const_mul]; congr 1; funext s; ring
      rw [hmul, integral_mul_exp_neg_Ioi hu]
      ring
    have hnn : ∀ s u : ℝ, 0 < s → 0 < u → 0 ≤ s * (1 - Real.cos u) * Real.exp (-s * u) := by
      intro s u hs hu
      have h1 : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
      positivity
    have houter : ∀ s : ℝ, 0 < s →
        ∫ u in Ioi (0 : ℝ), s * (1 - Real.cos u) * Real.exp (-s * u) = 1 / (s ^ 2 + 1) := by
      intro s hs
      have h1 : ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) = 1 / s := integral_exp_neg_real_Ioi hs
      have h2 : ∫ u in Ioi (0 : ℝ), Real.cos u * Real.exp (-s * u) = s / (s ^ 2 + 1) := by
        have h := integral_exp_neg_mul_Ioi (c := (s : ℂ) - Complex.I) (by simp; linarith)
        have hre := congrArg Complex.re h
        have hci : ((s : ℂ) - Complex.I)⁻¹.re = s / (s ^ 2 + 1) := by
          rw [Complex.inv_re, Complex.normSq_apply]
          simp [pow_two]
        rw [hci] at hre
        have hintc : IntegrableOn (fun u : ℝ => Complex.exp (-((s : ℂ) - Complex.I) * ↑u)) (Ioi 0) volume := by
          refine (integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0).mono' (by fun_prop) ?_
          exact Eventually.of_forall fun u => by simp [Complex.norm_exp, neg_mul]
        have hre2 : (∫ u in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) - Complex.I) * ↑u)).re =
            ∫ u in Ioi (0 : ℝ), (Complex.exp (-((s : ℂ) - Complex.I) * ↑u)).re :=
          (integral_re hintc).symm
        rw [hre2] at hre
        rw [← hre]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        have : -((s : ℂ) - Complex.I) * (u : ℂ) = ((-s * u : ℝ) : ℂ) + (u : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.exp_add, ← Complex.ofReal_exp, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
        ring
      have hsub : ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * Real.exp (-s * u) =
          (∫ u in Ioi (0 : ℝ), Real.exp (-s * u)) -
          (∫ u in Ioi (0 : ℝ), Real.cos u * Real.exp (-s * u)) := by
        have hi1 : IntegrableOn (fun u : ℝ => Real.exp (-s * u)) (Ioi 0) volume :=
          integrableOn_exp_mul_Ioi (by linarith) 0
        have hi2 : IntegrableOn (fun u : ℝ => Real.cos u * Real.exp (-s * u)) (Ioi 0) volume :=
          hi1.mono' (by fun_prop) (Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one u))
        rw [← integral_sub hi1 hi2]
        congr 1; funext u; ring
      calc ∫ u in Ioi (0 : ℝ), s * (1 - Real.cos u) * Real.exp (-s * u)
          = s * ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * Real.exp (-s * u) := by
            rw [← integral_const_mul]; congr 1; funext u; ring
        _ = s * (1 / s - s / (s ^ 2 + 1)) := by rw [hsub, h1, h2]
        _ = 1 / (s ^ 2 + 1) := by field_simp [hs.ne']; ring
    have htonelli : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.cos u) / u ^ 2) =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (1 / (s ^ 2 + 1)) := by
      have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 * (1 - Real.cos p.1) * Real.exp (-p.2 * p.1))) := by
        fun_prop
      have hL : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.cos u) / u ^ 2) =
          ∫⁻ u in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (s * (1 - Real.cos u) * Real.exp (-s * u)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        rw [hinner u hu, ofReal_integral_eq_lintegral_ofReal]
        · have hnn_s : ∀ s ∈ Ici (0 : ℝ), 0 ≤ s * Real.exp (-s * u) := fun s hs => by
            have : 0 ≤ s := hs; positivity
          have hint : IntegrableOn (fun s : ℝ => s * Real.exp (-s * u)) (Ioi 0) volume := by
            have hnn_s' : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ s * Real.exp (-s * u) := fun s hs => by
              have : 0 ≤ s := le_of_lt hs; positivity
            let F : ℝ → ℝ := fun s => -((s / u + 1 / u ^ 2) * Real.exp (-u * s))
            have hu0 : 0 < u := hu.out
            have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt F (s * Real.exp (-s * u)) s := by
              intro s _
              have ha : HasDerivAt (fun x : ℝ => x / u + 1 / u ^ 2) (1 / u) s := by
                simpa using ((hasDerivAt_id s).div_const u).add_const (1 / u ^ 2)
              have hb : HasDerivAt (fun x : ℝ => Real.exp (-u * x)) (-u * Real.exp (-u * s)) s := by
                have hlin : HasDerivAt (fun x : ℝ => -u * x) (-u) s := by
                  simpa using (hasDerivAt_id s).const_mul (-u)
                have hcomp := (Real.hasDerivAt_exp (-u * s)).comp s hlin
                rw [show Real.exp (-u * s) * -u = -u * Real.exp (-u * s) by ring] at hcomp
                exact hcomp
              have hmul := (ha.mul hb).neg
              have hEq : -((1 / u) * Real.exp (-u * s) + (s / u + 1 / u ^ 2) * (-u * Real.exp (-u * s))) =
                  s * Real.exp (-s * u) := by
                rw [show -u * s = -s * u by ring]
                have hun : u ≠ 0 := hu0.ne'
                calc -((1 / u) * Real.exp (-s * u) + (s / u + 1 / u ^ 2) * (-u * Real.exp (-s * u)))
                    = ((s / u) * u + ((1 / u ^ 2) * u - 1 / u)) * Real.exp (-s * u) := by ring
                  _ = (s + 0) * Real.exp (-s * u) := by field_simp [hun]; ring
                  _ = s * Real.exp (-s * u) := by ring
              rwa [hEq] at hmul
            have ht : Tendsto F atTop (𝓝 0) := by
              have h1 : Tendsto (fun s : ℝ => s * Real.exp (-u * s)) atTop (𝓝 0) := by
                have h0' : Tendsto (fun y : ℝ => y * Real.exp (-y)) atTop (𝓝 0) := by
                  simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
                have h := (h0'.comp (Tendsto.const_mul_atTop hu0 tendsto_id)).const_mul u⁻¹
                have hfeq : (fun x : ℝ => u⁻¹ * ((fun y => y * Real.exp (-y)) ∘ fun x => u * id x) x) =
                    fun s : ℝ => s * Real.exp (-u * s) := by
                  funext s; simp only [Function.comp_apply, id_eq]
                  rw [show -(u * s) = -u * s by ring]; field_simp [hu0.ne']
                rw [hfeq] at h; simpa using h
              have h2 : Tendsto (fun s : ℝ => Real.exp (-u * s)) atTop (𝓝 0) :=
                Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
              have h3 := ((h1.div_const u).add (h2.div_const (u ^ 2))).neg
              have hfun : (fun s : ℝ => -((s * Real.exp (-u * s)) / u + Real.exp (-u * s) / u ^ 2)) = F := by
                funext s; dsimp [F]; ring
              rw [hfun] at h3; simpa using h3
            exact integrableOn_Ioi_deriv_of_nonneg (Continuous.continuousWithinAt (by fun_prop)) hd hnn_s' ht
          convert hint.const_mul (1 - Real.cos u) using 1; ext s; ring
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          exact hnn s u hs hu
      have hR : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (1 / (s ^ 2 + 1)) =
          ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
            ENNReal.ofReal (s * (1 - Real.cos u) * Real.exp (-s * u)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have hs0 : 0 < s := hs
        rw [← houter s hs0, ofReal_integral_eq_lintegral_ofReal]
        · refine ((integrableOn_exp_mul_Ioi (by linarith : -s < 0) 0).const_mul (2 * s)).mono' (by fun_prop) ?_
          refine Eventually.of_forall fun u => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hs0, abs_of_pos (Real.exp_pos _)]
          have h1 : |1 - Real.cos u| ≤ 2 := by
            rw [abs_of_nonneg (by linarith [Real.cos_le_one u])]
            linarith [Real.neg_one_le_cos u]
          calc s * |1 - Real.cos u| * Real.exp (-s * u)
              ≤ s * 2 * Real.exp (-s * u) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hs0.le) (Real.exp_pos _).le
            _ = 2 * s * Real.exp (-s * u) := by ring
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact hnn s u hs0 hu
      rw [hL, hR]
      exact lintegral_lintegral_swap hm.aemeasurable
    have hLHS_int : IntegrableOn (fun u : ℝ => (1 - Real.cos u) / u ^ 2) (Ioi 0) volume := by
      refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        have : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
        positivity)]
      rw [htonelli, ← ofReal_integral_eq_lintegral_ofReal hinv_int (Eventually.of_forall fun _ => by positivity)]
      exact ENNReal.ofReal_lt_top
    have h1 : ENNReal.ofReal (∫ u in Ioi (0 : ℝ), (1 - Real.cos u) / u ^ 2) =
        ENNReal.ofReal (∫ s in Ioi (0 : ℝ), (1 / (s ^ 2 + 1) : ℝ)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hLHS_int (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
            have : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
            positivity),
          ofReal_integral_eq_lintegral_ofReal hinv_int (Eventually.of_forall fun _ => by positivity)]
      exact htonelli
    have hnnL : 0 ≤ ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) / u ^ 2 :=
      setIntegral_nonneg measurableSet_Ioi fun u _ => by
        have : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
        positivity
    rw [← hinv_eq]
    exact (ENNReal.ofReal_eq_ofReal_iff hnnL (by rw [hinv_eq]; positivity)).mp h1
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have habs : 0 < |t| := abs_pos.mpr ht
  have hcongr : EqOn (fun y : ℝ => (1 - Real.cos (t * y)) / y ^ 2)
      (fun y : ℝ => (1 - Real.cos (|t| * y)) / y ^ 2) (Ioi 0) := by
    intro y _
    dsimp only
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, neg_mul, Real.cos_neg]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hscale := integral_comp_mul_left_Ioi (fun u : ℝ => (1 - Real.cos u) / u ^ 2) 0 habs
  simp only [mul_zero] at hscale
  calc ∫ y in Ioi (0 : ℝ), (1 - Real.cos (|t| * y)) / y ^ 2
      = |t| ^ 2 * ∫ y in Ioi (0 : ℝ), (1 - Real.cos (|t| * y)) / (|t| * y) ^ 2 := by
        rw [← integral_const_mul]; congr 1; funext y; field_simp [habs.ne']
    _ = |t| ^ 2 * (|t|⁻¹ • ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) / u ^ 2) := by
        rw [hscale]
    _ = Real.pi / 2 * |t| := by
        rw [hbase, smul_eq_mul]; field_simp [habs.ne']
lemma integrableOn_neg_log_Ioc :
    IntegrableOn (fun x : ℝ => -Real.log x) (Ioc 0 1) volume := by
  have h1 : IntegrableOn (fun u : ℝ => u * Real.exp (-u)) (Ioi 0) volume := by
    have hnn : ∀ s ∈ Ici (0 : ℝ), 0 ≤ s * Real.exp (-s) := fun s hs => by
      have : 0 ≤ s := hs; positivity
    let F : ℝ → ℝ := fun s => -((s + 1) * Real.exp (-s))
    have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt F (s * Real.exp (-s)) s := by
      intro s _
      have ha : HasDerivAt (fun x : ℝ => x + 1) 1 s := (hasDerivAt_id s).add_const 1
      have hb : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-s)) s := by
        have hcomp := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
        rw [show Real.exp (-s) * -1 = -Real.exp (-s) by ring] at hcomp
        exact hcomp
      have hmul := (ha.mul hb).neg
      have hEq : -(1 * Real.exp (-s) + (s + 1) * -Real.exp (-s)) = s * Real.exp (-s) := by ring
      rwa [hEq] at hmul
    have ht : Tendsto F atTop (𝓝 0) := by
      have h0 : Tendsto (fun s : ℝ => s * Real.exp (-s)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have h3 := (h0.add h2).neg
      have hfun : (fun s : ℝ => -(s * Real.exp (-s) + Real.exp (-s))) = F := by
        funext s; dsimp [F]; ring
      rw [hfun] at h3; simpa using h3
    exact integrableOn_Ioi_deriv_of_nonneg (Continuous.continuousWithinAt (by fun_prop)) hd
      (fun s hs => hnn s (le_of_lt hs.out)) ht
  have hcov : ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (-Real.log x) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u * Real.exp (-u)) := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
    have himg : (fun u : ℝ => Real.exp (-u)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith [hu.out])⟩
      · intro hx
        exact ⟨-Real.log x, by show 0 < -Real.log x; linarith [Real.log_neg hx.1 hx.2],
          by simp [Real.exp_log hx.1]⟩
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (f := fun u : ℝ => Real.exp (-u)) (f' := fun u : ℝ => -Real.exp (-u))
      (fun u _ => by
        have hcomp := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
        rw [show Real.exp (-u) * -1 = -Real.exp (-u) by ring] at hcomp
        exact hcomp.hasDerivWithinAt)
      (fun a _ b _ h => by linarith [Real.exp_injective h])]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [abs_neg, abs_of_pos (by positivity : 0 < Real.exp (-u)),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; simp [Real.log_exp]; ring
  refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2))]
  rw [hcov, ← ofReal_integral_eq_lintegral_ofReal h1 (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have : 0 ≤ u := hu.le; positivity)]
  exact ENNReal.ofReal_lt_top
theorem integral_neg_log_div_one_add :
    ∫ x in Ioc (0 : ℝ) 1, -Real.log x / (1 + x) = Real.pi ^ 2 / 12 := by
  have hpow : ∀ k : ℕ, ∫ x in Ioc (0 : ℝ) 1, (-Real.log x) * x ^ k = 1 / ((k + 1 : ℝ) ^ 2) := by
    intro k
    have hk : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hsub := integral_comp_mul_left_Ioi (fun v : ℝ => v * Real.exp (-v)) 0 hk
    simp only [mul_zero] at hsub
    have hIoi : ∫ u in Ioi (0 : ℝ), u * Real.exp (-(k + 1 : ℝ) * u) = 1 / (k + 1 : ℝ) ^ 2 := by
      have h := integral_mul_exp_neg_Ioi hk
      have hcongr : (fun u : ℝ => u * Real.exp (-(k + 1 : ℝ) * u)) =
          fun u : ℝ => u * Real.exp (-u * (k + 1 : ℝ)) := by
        funext u; congr 2; ring
      rw [hcongr]; exact h
    have hcov : ∫ x in Ioc (0 : ℝ) 1, (-Real.log x) * x ^ k =
        ∫ u in Ioi (0 : ℝ), u * Real.exp (-(k + 1 : ℝ) * u) := by
      rw [integral_Ioc_eq_integral_Ioo]
      let φ : ℝ → ℝ := fun u => Real.exp (-u)
      have himg : φ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
        ext x; constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith [hu.out])⟩
        · intro hx
          refine ⟨-Real.log x, by have := Real.log_neg hx.1 hx.2; simp; exact this, ?_⟩
          simp [φ, Real.exp_log hx.1]
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (f := φ) (f' := fun u => -Real.exp (-u))
        (fun u _ => by
          have hcomp := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
          rw [show Real.exp (-u) * -1 = -Real.exp (-u) by ring] at hcomp
          exact hcomp.hasDerivWithinAt)
        (fun a _ b _ h => by dsimp [φ] at h; linarith [Real.exp_injective h])]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp only [φ, smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp, neg_neg, ← Real.exp_nat_mul]
      rw [show (k : ℝ) * (-u) = -(k : ℝ) * u by ring, mul_left_comm, ← Real.exp_add]
      congr 2; ring
    rw [hcov, hIoi]
  have hsum : HasSum (fun k : ℕ => (-1 : ℝ) ^ k / ((k + 1 : ℝ) ^ 2)) (Real.pi ^ 2 / 12) := by
    have hz : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
    have hz' : HasSum (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := by
      have := (hasSum_nat_add_iff' 1).mpr hz
      simpa [Finset.sum_range_one] using this
    have hev : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k + 2 : ℝ) ^ 2)) (Real.pi ^ 2 / 24) := by
      have h := hz'.mul_left (1 / 4 : ℝ)
      have heq : (fun i : ℕ => (1 / 4 : ℝ) * (1 / ((i : ℝ) + 1) ^ 2)) =
          fun k : ℕ => 1 / ((2 * (k : ℝ) + 2) ^ 2) := by
        funext k; field_simp; ring
      have hsval : (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 := by ring
      rwa [heq, hsval] at h
    have hsplit : ∀ k : ℕ, (-1 : ℝ) ^ k / ((k + 1 : ℝ) ^ 2) =
        1 / ((k + 1 : ℝ) ^ 2) - 2 * (if k % 2 = 1 then 1 / ((k + 1 : ℝ) ^ 2) else 0) := by
      intro k
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp [show m + m = 2 * m by ring, pow_mul]
      · simp [show (2 * m + 1) % 2 = 1 by omega, pow_add]; ring
    have hodd : HasSum (fun k : ℕ => if k % 2 = 1 then (1 : ℝ) / ((k + 1 : ℝ) ^ 2) else 0) (Real.pi ^ 2 / 24) := by
      have hinj : Function.Injective (fun m : ℕ => 2 * m + 1) := by intro a b h; dsimp at h; omega
      have hsupp : ∀ k ∉ Set.range (fun m : ℕ => 2 * m + 1),
          (if k % 2 = 1 then (1 : ℝ) / ((k + 1 : ℝ) ^ 2) else 0) = 0 := by
        intro k hk
        by_contra hne
        have hmod : k % 2 = 1 := by by_contra h; simp [h] at hne
        exact hk ⟨k / 2, by dsimp; omega⟩
      refine (hinj.hasSum_iff hsupp).mp ?_
      have heq : ((fun k : ℕ => if k % 2 = 1 then (1 : ℝ) / ((k + 1 : ℝ) ^ 2) else 0) ∘
          (fun m : ℕ => 2 * m + 1)) =
          fun m : ℕ => 1 / ((2 * (m : ℝ) + 2) ^ 2) := by
        funext m; simp only [Function.comp_apply]
        rw [if_pos (by omega)]
        push_cast; ring
      rw [heq]; exact hev
    have hfin := hz'.sub (hodd.mul_left 2)
    have hfeq : (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 -
        2 * (if k % 2 = 1 then 1 / ((k : ℝ) + 1) ^ 2 else 0)) =
        fun k : ℕ => (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2 := funext fun k => (hsplit k).symm
    rw [hfeq] at hfin
    simpa [show Real.pi ^ 2 / 6 - 2 * (Real.pi ^ 2 / 24) = Real.pi ^ 2 / 12 by ring] using hfin
  have hgeom : ∀ x : ℝ, 0 < x → ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (-x) ^ k = (1 - (-x) ^ N) / (1 + x) := by
    intro x hx N
    have h := geom_sum_eq (show (-x : ℝ) ≠ 1 by linarith) N
    have hd : -x - 1 = -(1 + x) := by ring
    rw [h, hd, div_neg, ← neg_div]
    congr 1; ring
  have hpart : ∀ N : ℕ,
      ∫ x in Ioc (0 : ℝ) 1, (-Real.log x) * ∑ k ∈ Finset.range N, (-x) ^ k =
        ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k + 1 : ℝ) ^ 2) := by
    intro N
    have heq : (fun x : ℝ => (-Real.log x) * ∑ k ∈ Finset.range N, (-x) ^ k) =
        fun x : ℝ => ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * ((-Real.log x) * x ^ k) := by
      funext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (-x : ℝ) = (-1) * x by ring, mul_pow]; ring
    rw [heq, integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, hpow k]; ring
    · intro k _
      refine (integrableOn_neg_log_Ioc.const_mul (1 : ℝ)).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hl : 0 ≤ -Real.log x := by linarith [Real.log_nonpos hx.1.le hx.2]
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_mul, abs_of_nonneg hl, abs_of_nonneg (pow_nonneg hx.1.le k), one_mul]
      exact mul_le_of_le_one_right hl (pow_le_one₀ hx.1.le hx.2)
  have htend_int : Tendsto (fun N : ℕ =>
      ∫ x in Ioc (0 : ℝ) 1, (-Real.log x) * ∑ k ∈ Finset.range N, (-x) ^ k)
      atTop (𝓝 (∫ x in Ioc (0 : ℝ) 1, -Real.log x / (1 + x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => -Real.log x)
      (fun N => by fun_prop)
      integrableOn_neg_log_Ioc
      (fun N => by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hl : 0 ≤ -Real.log x := by linarith [Real.log_nonpos hx.1.le hx.2]
        have hbd : |∑ k ∈ Finset.range N, (-x) ^ k| ≤ 1 := by
          rw [hgeom x hx.1 N, abs_div, abs_of_pos (by linarith [hx.1] : 0 < 1 + x)]
          have hpow1 : |(-x) ^ N| ≤ x ^ N := by rw [abs_pow, abs_neg, abs_of_pos hx.1]
          rw [div_le_one (by linarith [hx.1])]
          rcases eq_or_ne N 0 with rfl | hN
          · simp; linarith [hx.1]
          · calc |1 - (-x) ^ N| ≤ |(1 : ℝ)| + |(-x) ^ N| := abs_sub 1 ((-x) ^ N)
              _ = 1 + |(-x) ^ N| := by rw [abs_one]
              _ ≤ 1 + x ^ N := by linarith
              _ ≤ 1 + x := by
                have := pow_le_pow_of_le_one hx.1.le hx.2 (Nat.one_le_iff_ne_zero.mpr hN)
                linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hl]
        exact mul_le_of_le_one_right hl hbd)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          show ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), x ≠ 1 by
            rw [ae_iff]; simp] with x hx hx1
        have hlt : x < 1 := lt_of_le_of_ne hx.2 hx1
        have ht : Tendsto (fun N : ℕ => (-x) ^ N) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_neg, abs_of_pos hx.1]; exact hlt)
        have hlim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (-x) ^ k) atTop (𝓝 (1 / (1 + x))) := by
          have hcongr : (fun N : ℕ => ∑ k ∈ Finset.range N, (-x) ^ k) =
              fun N : ℕ => (1 - (-x) ^ N) / (1 + x) := funext (hgeom x hx.1)
          rw [hcongr]
          have h := (tendsto_const_nhds (x := (1 : ℝ)).sub ht).div_const (1 + x)
          simpa using h
        simpa [div_eq_mul_inv] using hlim.const_mul (-Real.log x))
  have htend_rhs : Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k + 1 : ℝ) ^ 2))
      atTop (𝓝 (Real.pi ^ 2 / 12)) := hsum.tendsto_sum_nat
  simp_rw [hpart] at htend_int
  exact tendsto_nhds_unique htend_int htend_rhs

set_option maxHeartbeats 2000000 in
lemma ostrowski_bundle :
  let cfAlpha : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x))
  let cfDigit : ℝ → ℕ → ℕ := fun α j => ⌊1 / cfAlpha α j⌋₊
  let convPair2 : ℝ → ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun α =>
    Nat.rec ((0, 1), (1, cfDigit α 0)) (fun j st =>
      (st.2, (cfDigit α (j + 1) * st.2.1 + st.1.1, cfDigit α (j + 1) * st.2.2 + st.1.2)))
  let convPair : ℝ → ℕ → ℕ × ℕ := fun α j => (convPair2 α j).1
  let convP : ℝ → ℕ → ℕ := fun α j => (convPair α j).1
  let convQ : ℝ → ℕ → ℕ := fun α j => (convPair α j).2
  let convQPrev : ℝ → ℕ → ℕ := fun α => Nat.rec 0 (fun j _ => convQ α j)
  let convTheta : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun j th => cfAlpha α (j + 1) * th)
  let convThetaPrev : ℝ → ℕ → ℝ := fun α => Nat.rec 1 (fun j _ => convTheta α j)
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, 0 < cfAlpha α j ∧ cfAlpha α j < 1 ∧ Irrational (cfAlpha α j)) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), 1 ≤ cfDigit α j) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), 1 / cfAlpha α j = (cfDigit α j : ℝ) + cfAlpha α (j + 1)) ∧
  (∀ {α : ℝ}, convQ α 0 = 1) ∧
  (∀ {α : ℝ}, convP α 0 = 0) ∧
  (∀ {α : ℝ}, convQ α 1 = cfDigit α 0) ∧
  (∀ {α : ℝ}, convP α 1 = 1) ∧
  (∀ {α : ℝ} (j : ℕ), convQ α (j + 1) = cfDigit α j * convQ α j + convQPrev α j) ∧
  (∀ {α : ℝ} (j : ℕ), convP α (j + 1) = cfDigit α j * convP α j + (match j with | 0 => 1 | k + 1 => convP α k)) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, 0 < convQ α j) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), convQ α j ≤ convQ α (j + 1)) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, 0 < convTheta α j) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), convTheta α j < convThetaPrev α j) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, (convQ α j : ℝ) * α - (convP α j : ℝ) = (-1 : ℝ) ^ j * convTheta α j) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, (convP α (j + 1) : ℤ) * convQ α j - (convP α j : ℤ) * convQ α (j + 1) = (-1 : ℤ) ^ j) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), (convQ α j : ℝ) * convThetaPrev α j + (Nat.cast (convQPrev α j) : ℝ) * convTheta α j = 1) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), convTheta α j < 1 / (convQ α (j + 1) : ℝ)) ∧
  (∀ (q : ℕ), ∑ ℓ ∈ Finset.Icc 1 q, (ℓ : ℝ) = (q : ℝ) * ((q : ℝ) + 1) / 2) := by
  intro cfAlpha cfDigit convPair2 convPair convP convQ convQPrev convTheta convThetaPrev
  let rec cfAlpha_irrational {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) :
      ∀ j : ℕ, 0 < cfAlpha α j ∧ cfAlpha α j < 1 ∧ Irrational (cfAlpha α j)
    | 0 => ⟨hα0, hα1, hirr⟩
    | j + 1 => by
        have ⟨h0, h1, hi⟩ := cfAlpha_irrational hα0 hα1 hirr j
        have hinv_irr : Irrational (1 / cfAlpha α j) := by
          simpa [one_div] using hi.inv
        have hfr_irr : Irrational (Int.fract (1 / cfAlpha α j)) := by
          rwa [Int.fract, irrational_sub_intCast_iff]
        have hfr_ne : Int.fract (1 / cfAlpha α j) ≠ 0 := hfr_irr.ne_zero
        refine ⟨lt_of_le_of_ne (Int.fract_nonneg _) hfr_ne.symm, Int.fract_lt_one _, hfr_irr⟩
  have cfDigit_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ) :
      1 ≤ cfDigit α j := by
    have ⟨h0, h1, _⟩ := cfAlpha_irrational hα0 hα1 hirr j
    have hgt : (1 : ℝ) ≤ 1 / cfAlpha α j := by
      rw [le_div_iff₀ h0]; linarith
    exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hgt).ne'
  have cfAlpha_rec {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ) :
      1 / cfAlpha α j = (cfDigit α j : ℝ) + cfAlpha α (j + 1) := by
    have ⟨h0, _, _⟩ := cfAlpha_irrational hα0 hα1 hirr j
    have hnn : 0 ≤ 1 / cfAlpha α j := by positivity
    change 1 / cfAlpha α j = (⌊1 / cfAlpha α j⌋₊ : ℝ) + Int.fract (1 / cfAlpha α j); rw [Int.fract]
    rw [← Int.natCast_floor_eq_floor hnn, Int.cast_natCast]
    ring
  have convQ_zero {α : ℝ} : convQ α 0 = 1 := rfl
  have convP_zero {α : ℝ} : convP α 0 = 0 := rfl
  have convQ_one {α : ℝ} : convQ α 1 = cfDigit α 0 := rfl
  have convP_one {α : ℝ} : convP α 1 = 1 := rfl
  have convQ_succ {α : ℝ} (j : ℕ) :
      convQ α (j + 1) = cfDigit α j * convQ α j + convQPrev α j := by
    cases j with
    | zero => simp [convQ, convQPrev, convPair, convPair2]
    | succ k => rfl
  have convP_succ {α : ℝ} (j : ℕ) :
      convP α (j + 1) = cfDigit α j * convP α j + (match j with | 0 => 1 | k + 1 => convP α k) := by
    cases j with
    | zero => simp [convP, convPair, convPair2]
    | succ k => rfl
  let rec convQ_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) :
      ∀ j : ℕ, 0 < convQ α j
    | 0 => by simp [convQ_zero]
    | 1 => by simp [convQ_one]; exact cfDigit_pos hα0 hα1 hirr 0
    | j + 2 => by
        have ha := cfDigit_pos hα0 hα1 hirr (j + 1)
        have hq := convQ_pos hα0 hα1 hirr (j + 1)
        rw [convQ_succ (j + 1)]; nlinarith
  have convQ_mono {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ) :
      convQ α j ≤ convQ α (j + 1) := by
    have ha := cfDigit_pos hα0 hα1 hirr j
    rw [convQ_succ]
    nlinarith
  have convQ_two_mul_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ) :
      2 * convQ α j ≤ convQ α (j + 2) := by
    have ha := cfDigit_pos hα0 hα1 hirr (j + 1)
    have hm := convQ_mono hα0 hα1 hirr j
    rw [convQ_succ (j + 1)]; simp only [convQPrev]; nlinarith
  let rec convQ_ge_two_pow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) :
      ∀ k : ℕ, 2 ^ k ≤ convQ α (2 * k)
    | 0 => by simp [convQ_zero]
    | k + 1 => by
        have ih := convQ_ge_two_pow hα0 hα1 hirr k
        have h2 := convQ_two_mul_le hα0 hα1 hirr (2 * k)
        have : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [this, pow_succ]; nlinarith
  have exists_convQ_gt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n : ℕ) :
      ∃ j : ℕ, n < convQ α j := by
    refine ⟨2 * n, ?_⟩
    have h1 := convQ_ge_two_pow hα0 hα1 hirr n
    have h2 : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  let rec convTheta_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) :
      ∀ j : ℕ, 0 < convTheta α j
    | 0 => hα0
    | j + 1 => mul_pos (cfAlpha_irrational hα0 hα1 hirr (j + 1)).1 (convTheta_pos hα0 hα1 hirr j)
  have convThetaPrev_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ) :
      0 < convThetaPrev α j := by
    cases j with
    | zero => simp [convThetaPrev]
    | succ k => exact convTheta_pos hα0 hα1 hirr k
  have convTheta_rec {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ) :
      convThetaPrev α j = (cfDigit α j : ℝ) * convTheta α j + convTheta α (j + 1) := by
    have hrec := cfAlpha_rec hα0 hα1 hirr j
    have h0 := (cfAlpha_irrational hα0 hα1 hirr j).1
    have hmul : 1 = ((cfDigit α j : ℝ) + cfAlpha α (j + 1)) * cfAlpha α j := by
      have := congrArg (· * cfAlpha α j) hrec
      field_simp [h0.ne'] at this
      linarith
    cases j with
    | zero =>
        change 1 = (↑(cfDigit α 0) + cfAlpha α 1) * α at hmul
        change 1 = ↑(cfDigit α 0) * α + cfAlpha α 1 * α; linarith [hmul]
    | succ k =>
        simp only [convThetaPrev, convTheta] at hmul ⊢
        have := congrArg (· * convTheta α k) hmul
        linarith
  have convTheta_lt_prev {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ) :
      convTheta α j < convThetaPrev α j := by
    have hrec := convTheta_rec hα0 hα1 hirr j
    have ha : (1 : ℝ) ≤ (cfDigit α j : ℝ) := by exact_mod_cast cfDigit_pos hα0 hα1 hirr j
    have hth := convTheta_pos hα0 hα1 hirr j
    have hth1 := convTheta_pos hα0 hα1 hirr (j + 1)
    nlinarith
  let rec conv_error {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) :
      ∀ j : ℕ, (convQ α j : ℝ) * α - (convP α j : ℝ) = (-1 : ℝ) ^ j * convTheta α j
    | 0 => by simp [convQ_zero, convP_zero, convTheta]
    | 1 => by
        have hrec := convTheta_rec hα0 hα1 hirr 0
        have hrec' : (1 : ℝ) = ↑(cfDigit α 0) * α + convTheta α 1 := hrec
        simp only [convQ_one, convP_one, pow_one]
        push_cast; linarith
    | j + 2 => by
        have ih0 := conv_error hα0 hα1 hirr j
        have ih1 := conv_error hα0 hα1 hirr (j + 1)
        have hrec := convTheta_rec hα0 hα1 hirr (j + 1)
        simp only [convThetaPrev] at hrec
        rw [convQ_succ (j + 1), convP_succ (j + 1)]
        simp only [convQPrev]
        push_cast
        have hstep :
            ((cfDigit α (j + 1) : ℝ) * convQ α (j + 1) + convQ α j) * α -
            ((cfDigit α (j + 1) : ℝ) * convP α (j + 1) + convP α j) =
            (cfDigit α (j + 1) : ℝ) * ((convQ α (j + 1) : ℝ) * α - convP α (j + 1)) +
            ((convQ α j : ℝ) * α - convP α j) := by ring
        rw [hstep, ih1, ih0]
        have hpow : (-1 : ℝ) ^ (j + 1) = -(-1 : ℝ) ^ j := by ring
        have hpow2 : (-1 : ℝ) ^ (j + 2) = (-1 : ℝ) ^ j := by ring
        rw [hpow, hpow2]
        have hrec' : convTheta α j = (cfDigit α (j + 1) : ℝ) * convTheta α (j + 1) + convTheta α (j + 2) :=
          hrec
        calc (cfDigit α (j + 1) : ℝ) * (-(-1 : ℝ) ^ j * convTheta α (j + 1)) + (-1 : ℝ) ^ j * convTheta α j
            = (-1 : ℝ) ^ j * (convTheta α j - (cfDigit α (j + 1) : ℝ) * convTheta α (j + 1)) := by ring
          _ = (-1 : ℝ) ^ j * convTheta α (j + 2) := by rw [hrec']; ring
  let rec conv_det {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) :
      ∀ j : ℕ, (convP α (j + 1) : ℤ) * convQ α j - (convP α j : ℤ) * convQ α (j + 1) = (-1 : ℤ) ^ j
    | 0 => by simp [convP_one, convQ_zero, convP_zero]
    | j + 1 => by
        have ih := conv_det hα0 hα1 hirr j
        rw [convP_succ (j + 1), convQ_succ (j + 1)]
        simp only [convQPrev]
        push_cast
        have : (-1 : ℤ) ^ (j + 1) = -(-1 : ℤ) ^ j := by ring
        rw [this]; linarith
  have conv_coprime {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ) :
      Nat.Coprime (convP α j) (convQ α j) := by
    cases j with
    | zero => simp [convP_zero, convQ_zero]
    | succ k =>
        have hd := conv_det hα0 hα1 hirr k
        have hunit : IsUnit ((-1 : ℤ) ^ k) := IsUnit.pow k isUnit_neg_one
        rw [Nat.isCoprime_iff_coprime.symm]
        refine ⟨(-1 : ℤ) ^ k * convQ α k, -((-1 : ℤ) ^ k * convP α k), ?_⟩
        have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by rw [← mul_pow]; norm_num
        have h1 : (-1 : ℤ) ^ k * (convQ α k : ℤ) * (convP α (k + 1) : ℤ) +
            -((-1 : ℤ) ^ k * (convP α k : ℤ)) * (convQ α (k + 1) : ℤ) =
            (-1 : ℤ) ^ k * ((convP α (k + 1) : ℤ) * convQ α k - (convP α k : ℤ) * convQ α (k + 1)) := by
          ring
        rw [h1, hd, hsq]
  have conv_theta_q_id {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ) :
      (convQ α j : ℝ) * convThetaPrev α j + (convQPrev α j : ℝ) * convTheta α j = 1 := by
    cases j with
    | zero => simp [convQ_zero, convThetaPrev, convQPrev]
    | succ k =>
        simp only [convThetaPrev, convQPrev]
        have he0 := conv_error hα0 hα1 hirr k
        have he1 := conv_error hα0 hα1 hirr (k + 1)
        have hdet : (convP α (k + 1) : ℝ) * convQ α k - (convP α k : ℝ) * convQ α (k + 1) =
            (-1 : ℝ) ^ k := by exact_mod_cast conv_det hα0 hα1 hirr k
        have hcalc : (-1 : ℝ) ^ k * ((convQ α (k + 1) : ℝ) * ((convQ α k : ℝ) * α - convP α k) -
            (convQ α k : ℝ) * ((convQ α (k + 1) : ℝ) * α - convP α (k + 1))) =
            (-1 : ℝ) ^ k * ((convP α (k + 1) : ℝ) * convQ α k - (convP α k : ℝ) * convQ α (k + 1)) := by
          ring
        rw [he0, he1, hdet] at hcalc
        have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        have hpow : (-1 : ℝ) ^ (k + 1) = -(-1 : ℝ) ^ k := by ring
        rw [hpow] at hcalc
        nlinarith
  have convQ_mul_theta_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ) :
      (convQ α j : ℝ) * convTheta α j < 1 := by
    have hid := conv_theta_q_id hα0 hα1 hirr j
    have hq := (show (0 : ℝ) < convQ α j by exact_mod_cast convQ_pos hα0 hα1 hirr j)
    have hlt := convTheta_lt_prev hα0 hα1 hirr j
    have hnn : 0 ≤ (convQPrev α j : ℝ) * convTheta α j :=
      mul_nonneg (Nat.cast_nonneg _) (convTheta_pos hα0 hα1 hirr j).le
    nlinarith
  have convQ_mul_theta_le_inv_digit {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ) :
      (convQ α j : ℝ) * convTheta α j ≤ 1 / (cfDigit α j : ℝ) := by
    have ha : (0 : ℝ) < cfDigit α j := by exact_mod_cast cfDigit_pos hα0 hα1 hirr j
    rw [le_div_iff₀ ha]
    have hid := conv_theta_q_id hα0 hα1 hirr j
    have hrec := convTheta_rec hα0 hα1 hirr j
    have hnn1 : 0 ≤ (convQ α j : ℝ) * convTheta α (j + 1) :=
      mul_nonneg (Nat.cast_nonneg _) (convTheta_pos hα0 hα1 hirr (j + 1)).le
    have hnn2 : 0 ≤ (convQPrev α j : ℝ) * convTheta α j :=
      mul_nonneg (Nat.cast_nonneg _) (convTheta_pos hα0 hα1 hirr j).le
    nlinarith
  have convQ_mul_theta_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ) :
      1 / ((cfDigit α j : ℝ) + 2) ≤ (convQ α j : ℝ) * convTheta α j := by
    have ha : (0 : ℝ) < (cfDigit α j : ℝ) + 2 := by positivity
    rw [div_le_iff₀ ha]
    have hid := conv_theta_q_id hα0 hα1 hirr j
    have hrec := convTheta_rec hα0 hα1 hirr j
    have hqp : (convQPrev α j : ℝ) ≤ (convQ α j : ℝ) := by
      cases j with
      | zero => simp [convQPrev]
      | succ k => exact_mod_cast convQ_mono hα0 hα1 hirr k
    have hth1 : convTheta α (j + 1) < convTheta α j := by
      simpa [convThetaPrev] using convTheta_lt_prev hα0 hα1 hirr (j + 1)
    have hqnn : (0 : ℝ) ≤ convQ α j := Nat.cast_nonneg _
    have hthnn : 0 ≤ convTheta α j := (convTheta_pos hα0 hα1 hirr j).le
    nlinarith
  have convTheta_lt_inv_convQ_succ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ) :
      convTheta α j < 1 / (convQ α (j + 1) : ℝ) := by
    have hq1 : (0 : ℝ) < convQ α (j + 1) := by exact_mod_cast convQ_pos hα0 hα1 hirr (j + 1)
    rw [lt_div_iff₀ hq1]
    have hid := conv_theta_q_id hα0 hα1 hirr (j + 1)
    simp only [convThetaPrev, convQPrev] at hid
    have hpos : 0 < (convQ α j : ℝ) * convTheta α (j + 1) :=
      mul_pos (by exact_mod_cast convQ_pos hα0 hα1 hirr j) (convTheta_pos hα0 hα1 hirr (j + 1))
    linarith
  have convQ_mul_theta_prev_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ) :
      (convQ α j : ℝ) * convThetaPrev α j ≤ 1 := by
    have hid := conv_theta_q_id hα0 hα1 hirr j
    have hnn : 0 ≤ (convQPrev α j : ℝ) * convTheta α j :=
      mul_nonneg (Nat.cast_nonneg _) (convTheta_pos hα0 hα1 hirr j).le
    linarith
  have sum_Icc_one_real (q : ℕ) :
      ∑ ℓ ∈ Finset.Icc 1 q, (ℓ : ℝ) = (q : ℝ) * ((q : ℝ) + 1) / 2 := by
    have h1 : ∑ ℓ ∈ Finset.Icc 1 q, ℓ = ∑ ℓ ∈ range (q + 1), ℓ := by
      have heq : Finset.Icc 1 q = (range (q + 1)).erase 0 := by ext x; simp [Finset.mem_Icc, Finset.mem_range]; omega
      have h := Finset.sum_erase_add (range (q + 1)) (fun x => x) (Finset.mem_range.mpr (Nat.succ_pos q))
      rw [heq]; omega
    have h2 : (∑ ℓ ∈ range (q + 1), ℓ) * 2 = (q + 1) * q := by
      simpa [Nat.add_sub_cancel] using Finset.sum_range_id_mul_two (q + 1)
    rw [← h1] at h2
    have h2r : ((∑ ℓ ∈ Finset.Icc 1 q, ℓ : ℕ) : ℝ) * 2 = ((q + 1 : ℕ) : ℝ) * (q : ℝ) := by exact_mod_cast h2
    push_cast at h2r ⊢; linarith
  refine ⟨cfAlpha_irrational, cfDigit_pos, cfAlpha_rec, convQ_zero, convP_zero, convQ_one, convP_one, convQ_succ, convP_succ, convQ_pos, convQ_mono, convTheta_pos, convTheta_lt_prev, conv_error, conv_det, conv_theta_q_id, convTheta_lt_inv_convQ_succ, sum_Icc_one_real⟩

set_option maxHeartbeats 2000000 in
lemma reciprocity_bundle :
  let cfAlpha : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x))
  let cfDigit : ℝ → ℕ → ℕ := fun α j => ⌊1 / cfAlpha α j⌋₊
  let convPair2 : ℝ → ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun α =>
    Nat.rec ((0, 1), (1, cfDigit α 0)) (fun j st =>
      (st.2, (cfDigit α (j + 1) * st.2.1 + st.1.1, cfDigit α (j + 1) * st.2.2 + st.1.2)))
  let convPair : ℝ → ℕ → ℕ × ℕ := fun α j => (convPair2 α j).1
  let convP : ℝ → ℕ → ℕ := fun α j => (convPair α j).1
  let convQ : ℝ → ℕ → ℕ := fun α j => (convPair α j).2
  let convQPrev : ℝ → ℕ → ℕ := fun α => Nat.rec 0 (fun j _ => convQ α j)
  let convTheta : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun j th => cfAlpha α (j + 1) * th)
  let convThetaPrev : ℝ → ℕ → ℝ := fun α => Nat.rec 1 (fun j _ => convTheta α j)
  let sawSum : ℝ → ℕ → ℝ := fun α n => ∑ k ∈ Icc 1 n, ((1 : ℝ) / 2 - Int.fract (α * k))
  let recN : ℝ → ℕ → ℕ → ℕ := fun α n => Nat.rec n (fun j k => ⌊(k : ℝ) * cfAlpha α j⌋₊)
  let recU : ℝ → ℕ → ℕ → ℝ := fun α n j => Int.fract (Nat.cast (recN α n j) * cfAlpha α j)
  let recErr : ℝ → ℕ → ℕ → ℝ := fun α n j => (n : ℝ) * convThetaPrev α j - Nat.cast (recN α n j)
  let recTerm : ℝ → ℕ → ℕ → ℝ := fun α n j => (1 / 2 : ℝ) * (recU α n j / cfAlpha α j) * (1 - recU α n j) - recU α n j / 2
  (∀ (α : ℝ) (j k : ℕ), cfAlpha (cfAlpha α j) k = cfAlpha α (j + k)) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α)
    (n : ℕ), ∀ K : ℕ,
    sawSum α n =
      (∑ j ∈ range K, (-1 : ℝ) ^ j * recTerm α n j) +
        (-1 : ℝ) ^ K * sawSum (cfAlpha α K) (recN α n K)) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n j : ℕ), recErr α n (j + 1) =
      Int.fract ((n : ℝ) * convTheta α j) -
        (⌊Int.fract ((n : ℝ) * convTheta α j) - recErr α n j * cfAlpha α j⌋ : ℝ)) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n : ℕ), ∀ j : ℕ, 0 ≤ recErr α n j ∧ recErr α n j < 4) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n j : ℕ), |recTerm α n j -
      (1 / 2 : ℝ) * (cfDigit α j : ℝ) *
        Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j))| ≤ 4) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n j : ℕ), |recTerm α n j| ≤ (cfDigit α j : ℝ) + 1) := by
  intro cfAlpha cfDigit convPair2 convPair convP convQ convQPrev convTheta convThetaPrev sawSum recN recU recErr recTerm
  obtain ⟨_t_ostrowski_bundle_0, _t_ostrowski_bundle_1, _t_ostrowski_bundle_2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _t_ostrowski_bundle_17⟩ := ostrowski_bundle
  have cfAlpha_irrational : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, 0 < cfAlpha α j ∧ cfAlpha α j < 1 ∧ Irrational (cfAlpha α j) := _t_ostrowski_bundle_0
  have cfDigit_pos : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), 1 ≤ cfDigit α j := _t_ostrowski_bundle_1
  have cfAlpha_rec : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), 1 / cfAlpha α j = (cfDigit α j : ℝ) + cfAlpha α (j + 1) := _t_ostrowski_bundle_2
  have sum_Icc_one_real : ∀ (q : ℕ), ∑ ℓ ∈ Finset.Icc 1 q, (ℓ : ℝ) = (q : ℝ) * ((q : ℝ) + 1) / 2 := _t_ostrowski_bundle_17
  have sawSum_reciprocity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n : ℕ) :
      sawSum α n + sawSum (cfAlpha α 1) ⌊(n : ℝ) * α⌋₊ =
        (1 / 2 : ℝ) * (Int.fract ((n : ℝ) * α) / α) * (1 - Int.fract ((n : ℝ) * α)) -
          Int.fract ((n : ℝ) * α) / 2 := by
    set m : ℕ := ⌊(n : ℝ) * α⌋₊
    set u : ℝ := Int.fract ((n : ℝ) * α)
    have hcount : ∑ k ∈ Finset.Icc (1 : ℕ) n, ⌊α * (k : ℝ)⌋₊ =
        ∑ j ∈ Finset.Icc (1 : ℕ) m, (n - ⌊(j : ℝ) / α⌋₊) := by
      have hL : ∑ k ∈ Finset.Icc (1 : ℕ) n, ⌊α * (k : ℝ)⌋₊ =
          ((Finset.Icc (1 : ℕ) n ×ˢ Finset.Icc (1 : ℕ) m).filter fun p => (p.2 : ℝ) ≤ α * p.1).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine sum_congr rfl fun k hk => ?_
        have hk_le : ⌊α * (k : ℝ)⌋₊ ≤ m := by
          apply Nat.floor_mono
          have hkr : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          rw [mul_comm (n : ℝ) α]; exact mul_le_mul_of_nonneg_left hkr hα0.le
        have hset : (Finset.Icc (1 : ℕ) m).filter (fun j : ℕ => (j : ℝ) ≤ α * k) =
            Finset.Icc (1 : ℕ) ⌊α * (k : ℝ)⌋₊ := by
          ext j; simp only [mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, _⟩, hle⟩
            exact ⟨h1, Nat.le_floor hle⟩
          · rintro ⟨h1, hle⟩
            exact ⟨⟨h1, le_trans hle hk_le⟩,
              le_trans (by exact_mod_cast hle) (Nat.floor_le (by positivity))⟩
        dsimp only; rw [← Finset.card_filter, hset]; simp [Nat.card_Icc]
      have hR : ∑ j ∈ Finset.Icc (1 : ℕ) m, (n - ⌊(j : ℝ) / α⌋₊) =
          ((Finset.Icc (1 : ℕ) n ×ˢ Finset.Icc (1 : ℕ) m).filter fun p => (p.2 : ℝ) ≤ α * p.1).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        refine sum_congr rfl fun j hj => ?_
        have hj_le : ⌊(j : ℝ) / α⌋₊ ≤ n := by
          apply Nat.floor_le_of_le
          rw [div_le_iff₀ hα0]
          have hjr : (j : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hj).2
          exact le_trans hjr (Nat.floor_le (by positivity))
        have hne_eq : ∀ k : ℕ, 1 ≤ k → (j : ℝ) ≠ α * (k : ℝ) := by
          intro k hk heq
          have : α = (j : ℝ) / (k : ℝ) := by
            field_simp [(show (0 : ℝ) < k by exact_mod_cast hk).ne']; linarith
          exact hirr ⟨(j : ℚ) / k, by push_cast; linarith⟩
        have hset : (Finset.Icc (1 : ℕ) n).filter (fun k : ℕ => (j : ℝ) ≤ α * k) =
            Finset.Icc (⌊(j : ℝ) / α⌋₊ + 1) n := by
          ext k; simp only [mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hk1, hkn⟩, hle⟩
            refine ⟨?_, hkn⟩
            have hlt : (j : ℝ) < α * k := lt_of_le_of_ne hle (hne_eq k hk1)
            have hlt2 : (j : ℝ) / α < k := (div_lt_iff₀ hα0).mpr (by linarith)
            exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr hlt2)
          · rintro ⟨hk1, hkn⟩
            refine ⟨⟨by omega, hkn⟩, ?_⟩
            have hlt : (j : ℝ) / α < k :=
              lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hk1)
            exact ((div_lt_iff₀ hα0).mp hlt).le.trans_eq (mul_comm _ _)
        dsimp only; rw [← Finset.card_filter, hset]; simp [Nat.card_Icc]
      rw [hL, hR]
    have hcount_r : ∑ k ∈ Finset.Icc (1 : ℕ) n, (⌊α * (k : ℝ)⌋₊ : ℝ) =
        ∑ j ∈ Finset.Icc (1 : ℕ) m, ((n : ℝ) - (⌊(j : ℝ) / α⌋₊ : ℝ)) := by
      have h : (∑ k ∈ Finset.Icc (1 : ℕ) n, (⌊α * (k : ℝ)⌋₊ : ℝ)) =
          ∑ j ∈ Finset.Icc (1 : ℕ) m, ((n - ⌊(j : ℝ) / α⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast hcount
      rw [h]
      refine sum_congr rfl fun j hj => ?_
      have hj_le : ⌊(j : ℝ) / α⌋₊ ≤ n := by
        apply Nat.floor_le_of_le
        rw [div_le_iff₀ hα0]
        exact le_trans (by exact_mod_cast (Finset.mem_Icc.mp hj).2) (Nat.floor_le (by positivity))
      exact Nat.cast_sub hj_le
    have hfl_eq : ∀ x : ℝ, 0 ≤ x → (⌊x⌋₊ : ℝ) = x - Int.fract x := fun x hx => by
      have := Int.fract_add_floor x
      rw [← Int.natCast_floor_eq_floor hx, Int.cast_natCast] at this
      linarith
    have hL_eval : ∑ k ∈ Finset.Icc 1 n, (⌊α * (k : ℝ)⌋₊ : ℝ) =
        α * (n : ℝ) * ((n : ℝ) + 1) / 2 - (n : ℝ) / 2 + sawSum α n := by
      have h1 : ∀ k ∈ Finset.Icc 1 n, (⌊α * (k : ℝ)⌋₊ : ℝ) =
          α * (k : ℝ) - (1 / 2 : ℝ) + ((1 : ℝ) / 2 - Int.fract (α * k)) := fun k _ => by
        rw [hfl_eq _ (by positivity)]; ring
      rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_Icc_one_real]
      simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; dsimp only [sawSum]
      ring
    have hfr_inv : ∀ j : ℕ, Int.fract ((j : ℝ) / α) = Int.fract (cfAlpha α 1 * j) := by
      intro j
      have hrec := cfAlpha_rec hα0 hα1 hirr 0
      have hrec' : 1 / α = (cfDigit α 0 : ℝ) + Int.fract (1 / α) := hrec
      have : (j : ℝ) / α = ((j : ℤ) * (cfDigit α 0 : ℤ) : ℤ) + Int.fract (1 / α) * j := by
        push_cast
        have h1 : (j : ℝ) / α = (j : ℝ) * (1 / α) := by ring
        rw [h1, hrec', one_div]; ring_nf
        rw [show Int.fract (↑(cfDigit α 0) + Int.fract α⁻¹) = Int.fract α⁻¹ by
          rw [add_comm, Int.fract_add_natCast, Int.fract_eq_self.mpr ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩]]
      rw [this, add_comm, Int.fract_add_intCast]; rfl
    have hR_eval : ∑ j ∈ Finset.Icc 1 m, ((n : ℝ) - (⌊(j : ℝ) / α⌋₊ : ℝ)) =
        (n : ℝ) * m - (m : ℝ) * ((m : ℝ) + 1) / (2 * α) + (m : ℝ) / 2 - sawSum (cfAlpha α 1) m := by
      have h1 : ∀ j ∈ Finset.Icc 1 m, (n : ℝ) - (⌊(j : ℝ) / α⌋₊ : ℝ) =
          (n : ℝ) - (j : ℝ) / α + (1 / 2 : ℝ) - ((1 : ℝ) / 2 - Int.fract (cfAlpha α 1 * j)) :=
        fun j _ => by rw [hfl_eq _ (by positivity), hfr_inv j]; ring
      rw [sum_congr rfl h1, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← sum_div,
        sum_Icc_one_real]
      simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; dsimp only [sawSum]
      field_simp [hα0.ne']
    rw [hL_eval, hR_eval] at hcount_r
    have hm_eq : (m : ℝ) = (n : ℝ) * α - u := by
      have := hfl_eq ((n : ℝ) * α) (by positivity)
      linarith
    have hbal : sawSum α n + sawSum (cfAlpha α 1) m =
        (n : ℝ) * m + ((n : ℝ) + m) / 2 - α * (n : ℝ) * ((n : ℝ) + 1) / 2 -
          (m : ℝ) * ((m : ℝ) + 1) / (2 * α) := by linarith
    rw [hbal, hm_eq]
    field_simp [hα0.ne']; ring
  have cfAlpha_add (α : ℝ) (j k : ℕ) : cfAlpha (cfAlpha α j) k = cfAlpha α (j + k) := by
    induction k with
    | zero => simp [cfAlpha]
    | succ k ih =>
        rw [show j + (k + 1) = (j + k) + 1 by ring]
        simp only [cfAlpha, ih]
  let rec sawSum_reciprocity_iter {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α)
      (n : ℕ) : ∀ K : ℕ,
      sawSum α n =
        (∑ j ∈ range K, (-1 : ℝ) ^ j * recTerm α n j) +
          (-1 : ℝ) ^ K * sawSum (cfAlpha α K) (recN α n K)
    | 0 => by simp [recN, cfAlpha]
    | K + 1 => by
        have ih := sawSum_reciprocity_iter hα0 hα1 hirr n K
        have ⟨ha0, ha1, hai⟩ := cfAlpha_irrational hα0 hα1 hirr K
        have hstep := sawSum_reciprocity ha0 ha1 hai (recN α n K)
        rw [cfAlpha_add α K 1] at hstep
        have hrec : sawSum (cfAlpha α K) (recN α n K) =
            recTerm α n K - sawSum (cfAlpha α (K + 1)) (recN α n (K + 1)) := by
          simp only [recTerm, recU, recN]; linarith
        rw [ih, sum_range_succ, hrec]
        have hpow : (-1 : ℝ) ^ (K + 1) = -(-1 : ℝ) ^ K := by ring
        rw [hpow]; ring
  have recErr_zero (α : ℝ) (n : ℕ) : recErr α n 0 = 0 := by
    simp [recErr, convThetaPrev, recN]
  have recErr_rec {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n j : ℕ) :
      recErr α n (j + 1) = recErr α n j * cfAlpha α j + recU α n j := by
    have ⟨ha0, _, _⟩ := cfAlpha_irrational hα0 hα1 hirr j
    have hfl : (recN α n (j + 1) : ℝ) = (recN α n j : ℝ) * cfAlpha α j - recU α n j := by
      have hnn : 0 ≤ (recN α n j : ℝ) * cfAlpha α j := by positivity
      have h := Int.fract_add_floor ((recN α n j : ℝ) * cfAlpha α j)
      rw [← Int.natCast_floor_eq_floor hnn, Int.cast_natCast] at h
      simp only [recN, recU]; linarith
    have hth : convThetaPrev α (j + 1) = convThetaPrev α j * cfAlpha α j := by
      cases j with
      | zero => simp [convThetaPrev, convTheta, cfAlpha]
      | succ k => simp [convThetaPrev, convTheta, mul_comm]
    simp only [recErr]
    rw [hth, hfl]; ring
  have recErr_eq_step {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n j : ℕ) :
      recErr α n (j + 1) =
        Int.fract ((n : ℝ) * convTheta α j) -
          (⌊Int.fract ((n : ℝ) * convTheta α j) - recErr α n j * cfAlpha α j⌋ : ℝ) := by
    have hth : convTheta α j = convThetaPrev α j * cfAlpha α j := by
      cases j with
      | zero => simp [convTheta, convThetaPrev, cfAlpha]
      | succ k => simp [convTheta, convThetaPrev, mul_comm]
    have h1 : (recN α n j : ℝ) * cfAlpha α j =
        (n : ℝ) * convTheta α j - recErr α n j * cfAlpha α j := by
      simp only [recErr]; rw [hth]; ring
    have hfl_add : (⌊(n : ℝ) * convTheta α j - recErr α n j * cfAlpha α j⌋ : ℝ) =
        (⌊(n : ℝ) * convTheta α j⌋ : ℝ) +
          (⌊Int.fract ((n : ℝ) * convTheta α j) - recErr α n j * cfAlpha α j⌋ : ℝ) := by
      have heq : (n : ℝ) * convTheta α j - recErr α n j * cfAlpha α j =
          (⌊(n : ℝ) * convTheta α j⌋ : ℝ) +
            (Int.fract ((n : ℝ) * convTheta α j) - recErr α n j * cfAlpha α j) := by
        have := Int.fract_add_floor ((n : ℝ) * convTheta α j); linarith
      rw [heq, add_comm, Int.floor_add_intCast]; push_cast; ring
    have hnn : 0 ≤ (recN α n j : ℝ) * cfAlpha α j := by
      have := (cfAlpha_irrational hα0 hα1 hirr j).1; positivity
    have hrecN : (recN α n (j + 1) : ℝ) =
        (⌊(n : ℝ) * convTheta α j - recErr α n j * cfAlpha α j⌋ : ℝ) := by
      rw [← h1, show recN α n (j + 1) = ⌊Nat.cast (recN α n j) * cfAlpha α j⌋₊ from rfl, ← Int.natCast_floor_eq_floor hnn, Int.cast_natCast]
    change (n : ℝ) * convTheta α j - (recN α n (j + 1) : ℝ) =
      Int.fract ((n : ℝ) * convTheta α j) -
        (⌊Int.fract ((n : ℝ) * convTheta α j) - recErr α n j * cfAlpha α j⌋ : ℝ)
    rw [hrecN, hfl_add]
    have := Int.fract_add_floor ((n : ℝ) * convTheta α j)
    linarith
  let rec recErr_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n : ℕ) :
      ∀ j : ℕ, 0 ≤ recErr α n j ∧ recErr α n j < 4
    | 0 => by rw [recErr_zero]; norm_num
    | 1 => by
        rw [show (1 : ℕ) = 0 + 1 from rfl, recErr_eq_step hα0 hα1 hirr n 0, recErr_zero, zero_mul, sub_zero]
        rw [Int.floor_eq_zero_iff.mpr ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, Int.cast_zero, sub_zero]; exact ⟨Int.fract_nonneg _, lt_trans (Int.fract_lt_one _) (by norm_num)⟩
    | j + 2 => by
        have ⟨h0, h4⟩ := recErr_bounds hα0 hα1 hirr n j
        have ⟨h1_0, _⟩ := recErr_bounds hα0 hα1 hirr n (j + 1)
        have ⟨ha0, ha1, _⟩ := cfAlpha_irrational hα0 hα1 hirr j
        have ⟨hb0, hb1, _⟩ := cfAlpha_irrational hα0 hα1 hirr (j + 1)
        have hprod : cfAlpha α j * cfAlpha α (j + 1) < 1 / 2 := by
          have hrec := cfAlpha_rec hα0 hα1 hirr j
          have hd : (1 : ℝ) ≤ (cfDigit α j : ℝ) := by exact_mod_cast cfDigit_pos hα0 hα1 hirr j
          have : 1 = ((cfDigit α j : ℝ) + cfAlpha α (j + 1)) * cfAlpha α j := by
            have := congrArg (· * cfAlpha α j) hrec
            field_simp [ha0.ne'] at this; linarith
          by_cases hd2 : (2 : ℝ) ≤ (cfDigit α j : ℝ)
          · have : cfAlpha α j < 1 / 2 := by nlinarith
            nlinarith
          · have hd1 : (cfDigit α j : ℝ) = 1 := by
              have hnat := cfDigit_pos hα0 hα1 hirr j
              have : cfDigit α j = 1 := by
                by_contra hne; have : 2 ≤ cfDigit α j := by omega
                have : (2 : ℝ) ≤ (cfDigit α j : ℝ) := by exact_mod_cast this
                exact hd2 this
              simp [this]
            rw [hd1] at this
            have : cfAlpha α j * cfAlpha α (j + 1) = cfAlpha α (j + 1) / (1 + cfAlpha α (j + 1)) := by
              have hpos : 0 < 1 + cfAlpha α (j + 1) := by linarith
              rw [eq_div_iff hpos.ne']
              calc cfAlpha α j * cfAlpha α (j + 1) * (1 + cfAlpha α (j + 1))
                  = ((1 + cfAlpha α (j + 1)) * cfAlpha α j) * cfAlpha α (j + 1) := by ring
                _ = cfAlpha α (j + 1) := by rw [← this, one_mul]
            rw [this, div_lt_iff₀ (by linarith)]; linarith
        have hr1 := recErr_rec hα0 hα1 hirr n j
        have hr2 := recErr_rec hα0 hα1 hirr n (j + 1)
        have hu1 : recU α n j < 1 := Int.fract_lt_one _
        have hu2 : recU α n (j + 1) < 1 := Int.fract_lt_one _
        have hu2_0 : 0 ≤ recU α n (j + 1) := Int.fract_nonneg _
        constructor
        · rw [hr2]; exact add_nonneg (mul_nonneg h1_0 hb0.le) hu2_0
        · nlinarith
  have recErr_reset {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n j : ℕ)
      (hreset : 4 * cfAlpha α j ≤ Int.fract ((n : ℝ) * convTheta α j)) :
      recErr α n (j + 1) = Int.fract ((n : ℝ) * convTheta α j) := by
    rw [recErr_eq_step hα0 hα1 hirr n j]
    have ⟨he0, he4⟩ := recErr_bounds hα0 hα1 hirr n j
    have ha0 := (cfAlpha_irrational hα0 hα1 hirr j).1
    have hfl : ⌊Int.fract ((n : ℝ) * convTheta α j) - recErr α n j * cfAlpha α j⌋ = 0 := by
      rw [Int.floor_eq_iff]; push_cast
      exact ⟨by nlinarith, by linarith [Int.fract_lt_one ((n : ℝ) * convTheta α j), mul_nonneg he0 ha0.le]⟩
    rw [hfl]; simp
  have recTerm_sub_main_abs_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n j : ℕ) :
      |recTerm α n j -
        (1 / 2 : ℝ) * (cfDigit α j : ℝ) *
          Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j))| ≤ 4 := by
    set a : ℝ := (cfDigit α j : ℝ)
    set αj : ℝ := cfAlpha α j
    set αj1 : ℝ := cfAlpha α (j + 1)
    set u : ℝ := recU α n j
    set v : ℝ := Int.fract ((n : ℝ) * convTheta α j)
    have ⟨ha0, ha1, _⟩ := cfAlpha_irrational hα0 hα1 hirr j
    have ⟨hb0, hb1, _⟩ := cfAlpha_irrational hα0 hα1 hirr (j + 1)
    have hinv : 1 / αj = a + αj1 := cfAlpha_rec hα0 hα1 hirr j
    have hu0 : 0 ≤ u := Int.fract_nonneg _
    have hu1 : u < 1 := Int.fract_lt_one _
    have hv0 : 0 ≤ v := Int.fract_nonneg _
    have hv1 : v < 1 := Int.fract_lt_one _
    have ⟨he0, he4⟩ := recErr_bounds hα0 hα1 hirr n j
    have hdist : ∃ k : ℤ, u - v = (k : ℝ) - recErr α n j * αj := by
      have hth : convTheta α j = convThetaPrev α j * αj := by
        cases j with
        | zero => simp [convTheta, convThetaPrev, αj, cfAlpha]
        | succ k => simp [convTheta, convThetaPrev, αj, mul_comm]
      have h1 : (recN α n j : ℝ) * αj = (n : ℝ) * convTheta α j - recErr α n j * αj := by
        simp only [recErr]; rw [hth]; ring
      refine ⟨⌊(n : ℝ) * convTheta α j⌋ - ⌊(recN α n j : ℝ) * αj⌋, ?_⟩
      push_cast
      have hf1 := Int.fract_add_floor ((n : ℝ) * convTheta α j)
      have hf2 := Int.fract_add_floor ((recN α n j : ℝ) * αj)
      dsimp [u, v, recU]; linarith
    rcases hdist with ⟨k, hk⟩
    have hquad_lip : |u * (1 - u) - v * (1 - v)| ≤ 4 * αj := by
      have hdiff : ∀ (x y : ℝ), Set.Mem (Set.Icc (0 : ℝ) 1) x → Set.Mem (Set.Icc (0 : ℝ) 1) y →
          |x * (1 - x) - y * (1 - y)| ≤ |x - y| := fun x y hx hy => by
        have : x * (1 - x) - y * (1 - y) = (1 - x - y) * (x - y) := by ring
        rw [this, abs_mul]
        have h1 : |1 - x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2, hy.2], by linarith [hx.1, hy.1]⟩
        exact mul_le_of_le_one_left (abs_nonneg _) h1
      by_cases h4α : 1 ≤ 4 * αj
      · have huq0 : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
        have hvq0 : 0 ≤ v * (1 - v) := mul_nonneg hv0 (by linarith)
        have huq1 : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
        have hvq1 : v * (1 - v) ≤ 1 / 4 := by nlinarith [sq_nonneg (v - 1 / 2)]
        rw [abs_le]; constructor <;> linarith
      · push Not at h4α
        have hlo : -1 < u - v := by linarith
        have hhi : u - v < 1 := by linarith
        by_cases hk0 : k = 0
        · rw [hk0, Int.cast_zero, zero_sub] at hk
          calc |u * (1 - u) - v * (1 - v)| ≤ |u - v| := hdiff u v ⟨hu0, hu1.le⟩ ⟨hv0, hv1.le⟩
            _ = recErr α n j * αj := by rw [hk, abs_neg, abs_of_nonneg (mul_nonneg he0 ha0.le)]
            _ ≤ 4 * αj := mul_le_mul_of_nonneg_right he4.le ha0.le
        · by_cases hk1 : k = 1
          · rw [hk1, Int.cast_one] at hk
            have h1 : (1 - u) + v = recErr α n j * αj := by linarith
            have h2 : u * (1 - u) ≤ 1 - u := mul_le_of_le_one_left (by linarith) hu1.le
            have h3 : v * (1 - v) ≤ v := mul_le_of_le_one_right hv0 (by linarith)
            rw [abs_le]; constructor <;> nlinarith
          · have : (k : ℝ) ≤ -1 ∨ (2 : ℝ) ≤ (k : ℝ) := by
              have : k ≤ -1 ∨ 2 ≤ k := by omega
              rcases this with h | h; left; exact_mod_cast h; right; exact_mod_cast h
            exfalso; rcases this with h | h <;> nlinarith
    have huq_bound : |u * (1 - u)| ≤ 1 / 4 := by
      rw [abs_of_nonneg (mul_nonneg hu0 (by linarith))]; nlinarith [sq_nonneg (u - 1 / 2)]
    have ha_αj : a * αj ≤ 1 := by
      have : (a + αj1) * αj = 1 := by
        have h1 := congrArg (· * αj) hinv
        rw [one_div_mul_cancel ha0.ne'] at h1; exact h1.symm
      nlinarith
    simp only [recTerm]
    have hrew : (1 / 2 : ℝ) * (u / αj) * (1 - u) - u / 2 - (1 / 2 : ℝ) * a * v * (1 - v) =
        (1 / 2 : ℝ) * a * (u * (1 - u) - v * (1 - v)) +
        (1 / 2 : ℝ) * αj1 * (u * (1 - u)) - u / 2 := by
      rw [show u / αj = u * (1 / αj) by ring, hinv]; ring
    rw [hrew]
    calc |(1 / 2 : ℝ) * a * (u * (1 - u) - v * (1 - v)) +
            (1 / 2 : ℝ) * αj1 * (u * (1 - u)) - u / 2|
        ≤ |(1 / 2 : ℝ) * a * (u * (1 - u) - v * (1 - v))| +
            |(1 / 2 : ℝ) * αj1 * (u * (1 - u))| + |u / 2| := by
          have h1 := abs_sub ((1 / 2 : ℝ) * a * (u * (1 - u) - v * (1 - v)) +
            (1 / 2 : ℝ) * αj1 * (u * (1 - u))) (u / 2)
          have h2 := abs_add_le ((1 / 2 : ℝ) * a * (u * (1 - u) - v * (1 - v)))
            ((1 / 2 : ℝ) * αj1 * (u * (1 - u)))
          linarith
      _ ≤ (1 / 2 : ℝ) * a * (4 * αj) + (1 / 2 : ℝ) * 1 * (1 / 4) + 1 / 2 := by
          have h1 : |(1 / 2 : ℝ) * a * (u * (1 - u) - v * (1 - v))| ≤ (1 / 2 : ℝ) * a * (4 * αj) := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left hquad_lip (by positivity)
          have h2 : |(1 / 2 : ℝ) * αj1 * (u * (1 - u))| ≤ (1 / 2 : ℝ) * 1 * (1 / 4) := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul (by linarith) huq_bound (abs_nonneg _) (by positivity)
          have h3 : |u / 2| ≤ 1 / 2 := by rw [abs_of_nonneg (by linarith)]; linarith
          linarith
      _ ≤ 4 := by nlinarith
  have recTerm_abs_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n j : ℕ) :
      |recTerm α n j| ≤ (cfDigit α j : ℝ) + 1 := by
    have ⟨ha0, _, _⟩ := cfAlpha_irrational hα0 hα1 hirr j
    have ⟨hb0, hb1, _⟩ := cfAlpha_irrational hα0 hα1 hirr (j + 1)
    have hinv : 1 / cfAlpha α j = (cfDigit α j : ℝ) + cfAlpha α (j + 1) :=
      cfAlpha_rec hα0 hα1 hirr j
    have hu0 : 0 ≤ recU α n j := Int.fract_nonneg _
    have hu1 : recU α n j < 1 := Int.fract_lt_one _
    have hq : recU α n j * (1 - recU α n j) ≤ 1 / 4 := by nlinarith [sq_nonneg (recU α n j - 1 / 2)]
    have hq0 : 0 ≤ recU α n j * (1 - recU α n j) := mul_nonneg hu0 (by linarith)
    simp only [recTerm]
    have : (1 / 2 : ℝ) * (recU α n j / cfAlpha α j) * (1 - recU α n j) =
        (1 / 2 : ℝ) * ((cfDigit α j : ℝ) + cfAlpha α (j + 1)) * (recU α n j * (1 - recU α n j)) := by
      rw [show recU α n j / cfAlpha α j = recU α n j * (1 / cfAlpha α j) by ring, hinv]; ring
    rw [this]
    have ht1 : (1 / 2 : ℝ) * ((cfDigit α j : ℝ) + cfAlpha α (j + 1)) * (recU α n j * (1 - recU α n j)) ≤
        (1 / 2 : ℝ) * ((cfDigit α j : ℝ) + 1) * (1 / 4) := by nlinarith
    have ht0 : 0 ≤ (1 / 2 : ℝ) * ((cfDigit α j : ℝ) + cfAlpha α (j + 1)) * (recU α n j * (1 - recU α n j)) := by
      positivity
    rw [abs_le]; constructor <;> linarith
  refine ⟨cfAlpha_add, sawSum_reciprocity_iter, recErr_eq_step, recErr_bounds, recTerm_sub_main_abs_le, recTerm_abs_le⟩

set_option maxHeartbeats 8000000 in
lemma gauss_map_bundle :
  let cfAlpha : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x))
  let cfDigit : ℝ → ℕ → ℕ := fun α j => ⌊1 / cfAlpha α j⌋₊
  let convPair2 : ℝ → ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun α =>
    Nat.rec ((0, 1), (1, cfDigit α 0)) (fun j st =>
      (st.2, (cfDigit α (j + 1) * st.2.1 + st.1.1, cfDigit α (j + 1) * st.2.2 + st.1.2)))
  let convPair : ℝ → ℕ → ℕ × ℕ := fun α j => (convPair2 α j).1
  let convP : ℝ → ℕ → ℕ := fun α j => (convPair α j).1
  let convQ : ℝ → ℕ → ℕ := fun α j => (convPair α j).2
  let convQPrev : ℝ → ℕ → ℕ := fun α => Nat.rec 0 (fun j _ => convQ α j)
  let convTheta : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun j th => cfAlpha α (j + 1) * th)
  let convThetaPrev : ℝ → ℕ → ℝ := fun α => Nat.rec 1 (fun j _ => convTheta α j)
  let gaussMap : ℝ → ℝ := fun x => Int.fract (1 / x)
  let gaussDensity : ℝ → ℝ := fun x => (Real.log 2)⁻¹ * (1 + x)⁻¹
  let gaussMeasure : Measure ℝ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (gaussDensity x))
  let cylTuple : List ℕ → ℕ × ℕ × ℕ × ℕ := List.rec (0, 1, 1, 0) (fun d _ st =>
    let (p, q, p', q') := st; (q, d * q + p, q', d * q' + p'))
  let cylMap : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; ((p : ℝ) + (p' : ℝ) * y) / ((q : ℝ) + (q' : ℝ) * y)
  let cylWeight : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; (1 + y) / (((q + p : ℝ) + (q' + p' : ℝ) * y) * ((q : ℝ) + (q' : ℝ) * y))
  let transferOp : (ℝ → ℝ) → ℝ → ℝ := fun g x => ∑' d : ℕ, cylWeight [d + 1] x * g (cylMap [d + 1] x)
  let gaussDelta : ℝ := (1 / 4 : ℝ) * Real.exp (-3 / 2)
  let renormP2 : (ℝ → ℝ) → ℝ → ℝ := fun g x => (transferOp (transferOp g) x - gaussDelta) / (1 - gaussDelta)
  let gaussMixRho : ℝ := Real.sqrt (1 - gaussDelta)
  let gaussMixC : ℝ := (Real.exp 2 - 1) / gaussMixRho
  let InCone2 : (ℝ → ℝ) → Prop := fun g => (∀ x ∈ Icc (0 : ℝ) 1, 0 < g x) ∧ Measurable g ∧ (∫ x, g x ∂gaussMeasure = 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, g x ≤ Real.exp (2 * |x - y|) * g y
  (IsProbabilityMeasure gaussMeasure) ∧
  (∀ (α : ℝ), gaussMap α = cfAlpha α 1) ∧
  (∀ (α : ℝ), ∀ k : ℕ, gaussMap^[k] α = cfAlpha α k) ∧
  (∀ {x : ℝ} (hx : 0 ≤ x), 0 < gaussDensity x) ∧
  (∀ {x : ℝ} (hx : 0 ≤ x), gaussDensity x ≤ (Real.log 2)⁻¹) ∧
  (∀ {x : ℝ} (hx : x ≤ 1) (hx0 : 0 ≤ x), (2 * Real.log 2)⁻¹ ≤ gaussDensity x) ∧
  (∀ {s : Set ℝ} (hs : MeasurableSet s), gaussMeasure s ≤ ENNReal.ofReal (Real.log 2)⁻¹ * (volume.restrict (Ioo (0 : ℝ) 1)) s) ∧
  (∀ᵐ x ∂gaussMeasure, x ∈ Ioo (0 : ℝ) 1) ∧
  (∀ᵐ x ∂gaussMeasure, Irrational x) ∧
  (∀ w : List ℕ, (∀ d ∈ w, 1 ≤ d) →
    let (p, q, p', q') := cylTuple w
    0 < q ∧ q' ≤ q ∧ p ≤ q ∧ (w ≠ [] → p' ≤ q' ∧ p' ≤ p ∧ 1 ≤ q')) ∧
  (∀ w : List ℕ,
    let (p, q, p', q') := cylTuple w
    (p : ℤ) * q' - (p' : ℤ) * q = (-1 : ℤ) ^ (w.length + 1)) ∧
  (∀ (y : ℝ), cylMap [] y = y) ∧
  (∀ (d : ℕ) (y : ℝ), cylMap [d] y = 1 / ((d : ℝ) + y)) ∧
  (∀ {d : ℕ} {w : List ℕ} (hd : 1 ≤ d) (hw : ∀ a ∈ w, 1 ≤ a)
    {y : ℝ} (hy : 0 ≤ y), cylMap (d :: w) y = cylMap [d] (cylMap w y)) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1), cylMap w y ∈ Ioo (0 : ℝ) 1) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y), |cylMap w x - cylMap w y| ≤ |x - y| / ((cylTuple w).2.1 : ℝ) ^ 2) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y), |cylMap w x - cylMap w y| ≤ |x - y|) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ} (hy : 0 ≤ y), 0 < cylWeight w y) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1), cylWeight w x ≤ Real.exp |x - y| * cylWeight w y) ∧
  (∀ {x : ℝ} (hx : 0 ≤ x), HasSum (fun d : ℕ => cylWeight [d + 1] x) 1) ∧
  (∀ {w₁ w₂ : List ℕ} (h₁ : ∀ d ∈ w₁, 1 ≤ d) (h₂ : ∀ d ∈ w₂, 1 ≤ d)
    {y : ℝ} (hy : 0 ≤ y), cylMap (w₁ ++ w₂) y = cylMap w₁ (cylMap w₂ y)) ∧
  (∀ {w₁ w₂ : List ℕ} (h₁ : ∀ d ∈ w₁, 1 ≤ d) (h₂ : ∀ d ∈ w₂, 1 ≤ d)
    {y : ℝ} (hy : 0 ≤ y), cylWeight (w₁ ++ w₂) y = cylWeight w₁ (cylMap w₂ y) * cylWeight w₂ y) ∧
  (∀ {g : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1), Summable (fun d : ℕ => cylWeight [d + 1] x * g (cylMap [d + 1] x))) ∧
  (∀ (d : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1), cylMap [d + 1] x ∈ Icc (0 : ℝ) 1) ∧
  (∀ (w : List ℕ), Measurable (cylMap w)) ∧
  (∀ (w : List ℕ), Measurable (cylWeight w)) ∧
  (Measurable gaussMap) ∧
  (∀ {g : ℝ → ℝ} (hg : Measurable g), Measurable (transferOp g)) ∧
  (∀ {g : ℝ → ℝ} (hg : Measurable g), ∀ m : ℕ, Measurable (transferOp^[m] g)) ∧
  (∀ {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hgb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M), ∀ m : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, |transferOp^[m] g x| ≤ M) ∧
  (∀ {g : ℝ → ℝ} (hg : Measurable g)
    (hg0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x)
    (hgM : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ M), ∫ x, transferOp g x ∂gaussMeasure = ∫ x, g x ∂gaussMeasure) ∧
  (MeasurePreserving gaussMap gaussMeasure gaussMeasure) ∧
  (∀ {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hgb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N), ∫ x, transferOp g x * h x ∂gaussMeasure = ∫ x, g x * h (gaussMap x) ∂gaussMeasure) ∧
  (∀ {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hgb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N), ∀ m : ℕ, ∫ x, transferOp^[m] g x * h x ∂gaussMeasure =
      ∫ x, g x * h (gaussMap^[m] x) ∂gaussMeasure) ∧
  (0 < gaussMixRho) ∧
  (gaussMixRho < 1) ∧
  (0 < gaussMixC) ∧
  (∀ {g : ℝ → ℝ} (hg : InCone2 g) (m : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1), |transferOp^[m] g x - 1| ≤ gaussMixC * gaussMixRho ^ m) ∧
  (∀ {a b q₁ q₀ C D : ℝ} (hab : a ≤ b) (hb1 : b ≤ 1)
    (ha0 : 0 ≤ a) (hq₁ : 0 < q₁) (hq₀ : 0 ≤ q₀) (hqle : q₀ ≤ q₁)
    (hΔ : D * q₁ - C * q₀ ≠ 0), ‖∫ y in a..b, ((1 / (q₁ + q₀ * y) ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((C + D * y) / (q₁ + q₀ * y)))‖ ≤
      4 / |D * q₁ - C * q₀|) ∧
  (∀ {g : ℝ → ℝ} (hg : InCone2 g) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1), Real.exp (-2) ≤ g x ∧ g x ≤ Real.exp 2) := by
  intro cfAlpha cfDigit convPair2 convPair convP convQ convQPrev convTheta convThetaPrev gaussMap gaussDensity gaussMeasure cylTuple cylMap cylWeight transferOp gaussDelta renormP2 gaussMixRho gaussMixC InCone2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := ostrowski_bundle
  have gaussMap_eq_cfAlpha_one (α : ℝ) : gaussMap α = cfAlpha α 1 := rfl
  let rec gaussMap_iter_eq_cfAlpha (α : ℝ) : ∀ k : ℕ, gaussMap^[k] α = cfAlpha α k
    | 0 => rfl
    | k + 1 => by
        rw [Function.iterate_succ_apply', gaussMap_iter_eq_cfAlpha α k]
  have gaussDensity_pos {x : ℝ} (hx : 0 ≤ x) : 0 < gaussDensity x := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : 0 < 1 + x := by linarith
    simp only [gaussDensity]; positivity
  have gaussDensity_le {x : ℝ} (hx : 0 ≤ x) : gaussDensity x ≤ (Real.log 2)⁻¹ := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [gaussDensity]
    calc (Real.log 2)⁻¹ * (1 + x)⁻¹ ≤ (Real.log 2)⁻¹ * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact inv_le_one_of_one_le₀ (by linarith)
      _ = _ := mul_one _
  have gaussDensity_ge {x : ℝ} (hx : x ≤ 1) (hx0 : 0 ≤ x) :
      (2 * Real.log 2)⁻¹ ≤ gaussDensity x := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [gaussDensity]
    rw [mul_inv]
    calc (2 : ℝ)⁻¹ * (Real.log 2)⁻¹ = (Real.log 2)⁻¹ * (2 : ℝ)⁻¹ := mul_comm _ _
      _ ≤ (Real.log 2)⁻¹ * (1 + x)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact inv_anti₀ (by linarith) (by linarith)
  have integral_inv_one_add_Ioo :
      ∫ x in Ioo (0 : ℝ) 1, (1 + x)⁻¹ = Real.log 2 := by
    rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 + x)⁻¹ x := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      have hpos : 0 < 1 + x := by linarith [hx.1]
      have h := (Real.hasDerivAt_log hpos.ne').comp x ((hasDerivAt_id x).const_add 1)
      change HasDerivAt (fun t : ℝ => Real.log (1 + t)) ((1 + x)⁻¹ * 1) x at h
      simpa only [mul_one] using h
    have hcont : ContinuousOn (fun x : ℝ => (1 + x)⁻¹) (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact (continuousOn_const.add continuousOn_id).inv₀ fun x hx => by
        change 1 + x ≠ 0; linarith [hx.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    norm_num
  have gaussMeasure_univ : gaussMeasure Set.univ = 1 := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hint : IntegrableOn gaussDensity (Ioo (0 : ℝ) 1) volume := by
      have hcont : ContinuousOn gaussDensity (Icc (0 : ℝ) 1) := by
        have : gaussDensity = fun x : ℝ => (Real.log 2)⁻¹ * (1 + x)⁻¹ := rfl
        rw [this]
        exact continuousOn_const.mul ((continuousOn_const.add continuousOn_id).inv₀ fun x hx => by
          change 1 + x ≠ 0; linarith [hx.1])
      exact (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    dsimp only [gaussMeasure]; rw [ withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact (gaussDensity_pos hx.1.le).le)]
    simp only [gaussDensity, integral_const_mul, integral_inv_one_add_Ioo]
    rw [inv_mul_cancel₀ hlog.ne', ENNReal.ofReal_one]
  have isProb_gaussMeasure : IsProbabilityMeasure gaussMeasure :=
    ⟨gaussMeasure_univ⟩
  haveI : IsProbabilityMeasure gaussMeasure := isProb_gaussMeasure
  have gaussMeasure_le_volume {s : Set ℝ} (hs : MeasurableSet s) :
      gaussMeasure s ≤ ENNReal.ofReal (Real.log 2)⁻¹ * (volume.restrict (Ioo (0 : ℝ) 1)) s := by
    dsimp only [gaussMeasure]; rw [ withDensity_apply _ hs]
    calc ∫⁻ x in s, ENNReal.ofReal (gaussDensity x) ∂(volume.restrict (Ioo (0 : ℝ) 1))
        ≤ ∫⁻ x in s, ENNReal.ofReal (Real.log 2)⁻¹ ∂(volume.restrict (Ioo (0 : ℝ) 1)) := by
            refine lintegral_mono_ae ?_
            have hmem : ∀ᵐ x ∂((volume.restrict (Ioo (0 : ℝ) 1)).restrict s), x ∈ Ioo (0 : ℝ) 1 :=
              Measure.ae_mono' (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
                (ae_restrict_mem measurableSet_Ioo)
            filter_upwards [hmem] with x hx
            exact ENNReal.ofReal_le_ofReal (gaussDensity_le hx.1.le)
      _ = ENNReal.ofReal (Real.log 2)⁻¹ * (volume.restrict (Ioo (0 : ℝ) 1)) s := by
            rw [setLIntegral_const]
  have ae_mem_Ioo_gaussMeasure : ∀ᵐ x ∂gaussMeasure, x ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; dsimp only [gaussMeasure]
    have hnull : (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo (0 : ℝ) 1)ᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo.compl, Set.compl_inter_self, measure_empty]
    exact withDensity_absolutelyContinuous _ _ hnull
  have ae_irrational_gaussMeasure : ∀ᵐ x ∂gaussMeasure, Irrational x := by
    rw [ae_iff]
    have hq : (volume : Measure ℝ) {x : ℝ | ¬Irrational x} = 0 := by
      have hsub : {x : ℝ | ¬Irrational x} = Set.range ((↑) : ℚ → ℝ) := by
        ext x; simp [Irrational]
      rw [hsub]
      exact (Set.countable_range _).measure_zero volume
    have hvr : (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | ¬Irrational x} = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq hq)
    exact withDensity_absolutelyContinuous _ _ hvr
  let rec cylTuple_bounds : ∀ w : List ℕ, (∀ d ∈ w, 1 ≤ d) →
      let (p, q, p', q') := cylTuple w
      0 < q ∧ q' ≤ q ∧ p ≤ q ∧ (w ≠ [] → p' ≤ q' ∧ p' ≤ p ∧ 1 ≤ q')
    | [], _ => by simp [cylTuple]
    | [d], hd => by
        have hd1 : 1 ≤ d := hd d (by simp)
        simp only [cylTuple]
        refine ⟨by omega, by omega, by omega, fun _ => ⟨by omega, by omega, by omega⟩⟩
    | d :: d2 :: rest, hd => by
        have hd1 : 1 ≤ d := hd d (by simp)
        have ih := cylTuple_bounds (d2 :: rest) (fun x hx => hd x (List.mem_cons_of_mem _ hx))
        rcases hct : cylTuple (d2 :: rest) with ⟨p, q, p', q'⟩
        rw [hct] at ih; dsimp only at ih
        rcases ih with ⟨hqpos, hq'q, hpq, hne⟩
        rcases hne (by simp) with ⟨hp'q', hp'p, hq'1⟩
        show 0 < (cylTuple (d :: d2 :: rest)).2.1 ∧
          (cylTuple (d :: d2 :: rest)).2.2.2 ≤ (cylTuple (d :: d2 :: rest)).2.1 ∧
          (cylTuple (d :: d2 :: rest)).1 ≤ (cylTuple (d :: d2 :: rest)).2.1 ∧
          (d :: d2 :: rest ≠ [] →
            (cylTuple (d :: d2 :: rest)).2.2.1 ≤ (cylTuple (d :: d2 :: rest)).2.2.2 ∧
            (cylTuple (d :: d2 :: rest)).2.2.1 ≤ (cylTuple (d :: d2 :: rest)).1 ∧
            1 ≤ (cylTuple (d :: d2 :: rest)).2.2.2)
        rw [show cylTuple (d :: d2 :: rest) = (let (p, q, p', q') := cylTuple (d2 :: rest); (q, d * q + p, q', d * q' + p')) from rfl, hct]
        dsimp only
        refine ⟨by nlinarith, by nlinarith, by nlinarith, fun _ => ⟨by nlinarith, hq'q, by nlinarith⟩⟩
  let rec cylTuple_q_ge_two : ∀ w : List ℕ, (∀ d ∈ w, 1 ≤ d) → 2 ≤ w.length →
      2 ≤ (cylTuple w).2.1
    | [], _, h => by simp at h
    | [_], _, h => by simp at h
    | d :: d2 :: rest, hd, _ => by
        have hd1 : 1 ≤ d := hd d (by simp)
        have hd2 : 1 ≤ d2 := hd d2 (by simp)
        have ih := cylTuple_bounds (d2 :: rest) (fun x hx => hd x (List.mem_cons_of_mem _ hx))
        rcases hct : cylTuple (d2 :: rest) with ⟨p, q, p', q'⟩
        rw [hct] at ih; dsimp only at ih
        have hq1 : 1 ≤ q := ih.1
        have hp1 : 1 ≤ p := by
          cases rest with
          | nil =>
              simp only [cylTuple, Prod.mk.injEq] at hct
              omega
          | cons d3 rs =>
              have hih2 := cylTuple_bounds (d3 :: rs) (fun x hx => hd x (by simp [hx]))
              rcases hct2 : cylTuple (d3 :: rs) with ⟨p0, q0, p0', q0'⟩
              rw [hct2] at hih2; dsimp only at hih2
              rw [show cylTuple (d2 :: d3 :: rs) = (let (p, q, p', q') := cylTuple (d3 :: rs); (q, d2 * q + p, q', d2 * q' + p')) from rfl, hct2] at hct
              dsimp only at hct
              simp only [Prod.mk.injEq] at hct
              omega
        show 2 ≤ (cylTuple (d :: d2 :: rest)).2.1
        rw [show cylTuple (d :: d2 :: rest) = (let (p, q, p', q') := cylTuple (d2 :: rest); (q, d * q + p, q', d * q' + p')) from rfl, hct]; dsimp only; nlinarith
  let rec cylTuple_det : ∀ w : List ℕ,
      let (p, q, p', q') := cylTuple w
      (p : ℤ) * q' - (p' : ℤ) * q = (-1 : ℤ) ^ (w.length + 1)
    | [] => by simp [cylTuple]
    | d :: rest => by
        have ih := cylTuple_det rest
        rcases hct : cylTuple rest with ⟨p, q, p', q'⟩
        rw [hct] at ih; dsimp only at ih
        simp only [cylTuple, hct, List.length_cons]
        push_cast
        have hpow : (-1 : ℤ) ^ (rest.length + 1 + 1) = -(-1 : ℤ) ^ (rest.length + 1) := by ring
        rw [hpow]; linarith
  have cylMap_nil (y : ℝ) : cylMap [] y = y := by simp [cylMap, cylTuple]
  have cylMap_singleton (d : ℕ) (y : ℝ) : cylMap [d] y = 1 / ((d : ℝ) + y) := by
    simp [cylMap, cylTuple]
  have cylMap_cons {d : ℕ} {w : List ℕ} (hd : 1 ≤ d) (hw : ∀ a ∈ w, 1 ≤ a)
      {y : ℝ} (hy : 0 ≤ y) :
      cylMap (d :: w) y = cylMap [d] (cylMap w y) := by
    have hb := cylTuple_bounds w hw
    rcases hct : cylTuple w with ⟨p, q, p', q'⟩
    rw [hct] at hb
    have hq : (0 : ℝ) < q := by exact_mod_cast hb.1
    have hq' : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have hp' : (0 : ℝ) ≤ p' := Nat.cast_nonneg _
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hden : 0 < (q : ℝ) + (q' : ℝ) * y := by nlinarith
    have hden2 : 0 < ((d : ℝ) * q + p) + ((d : ℝ) * q' + p') * y := by nlinarith
    simp only [cylMap, cylTuple, hct]
    push_cast
    field_simp [hden.ne', hden2.ne']
    ring
  have cylMap_mem_Ioo {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
      cylMap w y ∈ Ioo (0 : ℝ) 1 := by
    induction w generalizing y with
    | nil => simpa [cylMap_nil] using hy
    | cons d rest ih =>
        have hd : 1 ≤ d := hw d (by simp)
        have hrest : ∀ a ∈ rest, 1 ≤ a := fun a ha => hw a (List.mem_cons_of_mem _ ha)
        have hmy := ih hrest hy
        rw [cylMap_cons hd hrest hy.1.le, cylMap_singleton]
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have hden : 0 < (d : ℝ) + cylMap rest y := by linarith [hmy.1]
        refine ⟨one_div_pos.mpr hden, (div_lt_one hden).mpr (by linarith [hmy.1])⟩
  have cylMap_sub_abs {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {x y : ℝ}
      (hx : 0 ≤ x) (hy : 0 ≤ y) :
      |cylMap w x - cylMap w y| ≤ |x - y| / ((cylTuple w).2.1 : ℝ) ^ 2 := by
    have hb := cylTuple_bounds w hw
    have hdet := cylTuple_det w
    rcases hct : cylTuple w with ⟨p, q, p', q'⟩
    rw [hct] at hb hdet
    have hq : (0 : ℝ) < q := by exact_mod_cast hb.1
    have hq' : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have hdx : (q : ℝ) ≤ (q : ℝ) + (q' : ℝ) * x := by nlinarith
    have hdy : (q : ℝ) ≤ (q : ℝ) + (q' : ℝ) * y := by nlinarith
    have hdx_pos : 0 < (q : ℝ) + (q' : ℝ) * x := lt_of_lt_of_le hq hdx
    have hdy_pos : 0 < (q : ℝ) + (q' : ℝ) * y := lt_of_lt_of_le hq hdy
    have heq : cylMap w x - cylMap w y =
        ((p' : ℝ) * q - (p : ℝ) * q') * (x - y) /
          (((q : ℝ) + (q' : ℝ) * x) * ((q : ℝ) + (q' : ℝ) * y)) := by
      simp only [cylMap, hct]
      field_simp [hdx_pos.ne', hdy_pos.ne']; ring
    have hdet_abs : |(p' : ℝ) * q - (p : ℝ) * q'| = 1 := by
      have hr : (p : ℝ) * q' - (p' : ℝ) * q = (-1 : ℝ) ^ (w.length + 1) := by exact_mod_cast hdet
      rw [show (p' : ℝ) * q - (p : ℝ) * q' = -((p : ℝ) * q' - (p' : ℝ) * q) by ring, abs_neg, hr]
      simp
    rw [heq, abs_div, abs_mul, hdet_abs, one_mul, abs_of_pos (mul_pos hdx_pos hdy_pos)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)
  have cylMap_lip_one {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {x y : ℝ}
      (hx : 0 ≤ x) (hy : 0 ≤ y) :
      |cylMap w x - cylMap w y| ≤ |x - y| := by
    have h := cylMap_sub_abs hw hx hy
    have hq : (1 : ℝ) ≤ (cylTuple w).2.1 := by exact_mod_cast (cylTuple_bounds w hw).1
    calc |cylMap w x - cylMap w y|
        ≤ |x - y| / ((cylTuple w).2.1 : ℝ) ^ 2 := h
      _ ≤ |x - y| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by nlinarith)
      _ = |x - y| := div_one _
  have cylMap_lip_quarter {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (hlen : 2 ≤ w.length)
      {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      |cylMap w x - cylMap w y| ≤ (1 / 4 : ℝ) * |x - y| := by
    have h := cylMap_sub_abs hw hx hy
    have hq : (2 : ℝ) ≤ (cylTuple w).2.1 := by exact_mod_cast cylTuple_q_ge_two w hw hlen
    calc |cylMap w x - cylMap w y|
        ≤ |x - y| / ((cylTuple w).2.1 : ℝ) ^ 2 := h
      _ ≤ |x - y| / 4 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by nlinarith)
      _ = (1 / 4 : ℝ) * |x - y| := by ring
  have cylWeight_pos {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ} (hy : 0 ≤ y) :
      0 < cylWeight w y := by
    have hb := cylTuple_bounds w hw
    rcases hct : cylTuple w with ⟨p, q, p', q'⟩
    rw [hct] at hb
    have hq : (0 : ℝ) < q := by exact_mod_cast hb.1
    simp only [cylWeight, hct]; positivity
  have cylWeight_log_lip {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {x y : ℝ}
      (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
      cylWeight w x ≤ Real.exp |x - y| * cylWeight w y := by
    have hb := cylTuple_bounds w hw
    rcases hct : cylTuple w with ⟨p, q, p', q'⟩
    rw [hct] at hb
    set A : ℝ := (q : ℝ) + (p : ℝ)
    set B : ℝ := (q' : ℝ) + (p' : ℝ)
    set C : ℝ := (q : ℝ)
    set D : ℝ := (q' : ℝ)
    have hA : 0 < A := by
      have hq : (0 : ℝ) < q := by exact_mod_cast hb.1
      have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      dsimp [A]; linarith
    have hC : 0 < C := by dsimp [C]; exact_mod_cast hb.1
    have hB0 : 0 ≤ B := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hD0 : 0 ≤ D := Nat.cast_nonneg _
    by_cases hnil : w = []
    · subst hnil; simp only [cylWeight, cylTuple, Nat.cast_one, Nat.cast_zero, add_zero, zero_add,
        zero_mul, one_mul, mul_one]
      rw [div_self (by linarith [hx.1]), div_self (by linarith [hy.1]), mul_one]
      exact Real.one_le_exp (abs_nonneg _)
    have hBA : B ≤ A := by
      have h1 : (q' : ℝ) ≤ q := by exact_mod_cast hb.2.1
      have h2 : (p' : ℝ) ≤ p := by exact_mod_cast (hb.2.2.2 hnil).2.1
      dsimp [A, B]; linarith
    have hDC : D ≤ C := by dsimp [D, C]; exact_mod_cast hb.2.1
    let f : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (A + B * t) - Real.log (C + D * t)
    have hf_eq : ∀ t ∈ Icc (0 : ℝ) 1, Real.log (cylWeight w t) = f t := by
      intro t ht
      simp only [cylWeight, hct]
      have h1 : 0 < 1 + t := by linarith [ht.1]
      have h2 : 0 < A + B * t := by nlinarith [ht.1]
      have h3 : 0 < C + D * t := by nlinarith [ht.1]
      rw [Real.log_div h1.ne' (mul_pos h2 h3).ne', Real.log_mul h2.ne' h3.ne']
      dsimp [f, A, B, C, D]; ring
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt f (1 / (1 + t) - B / (A + B * t) - D / (C + D * t)) t := by
      intro t ht
      have h1 : 0 < 1 + t := by linarith [ht.1]
      have h2 : 0 < A + B * t := by nlinarith [ht.1]
      have h3 : 0 < C + D * t := by nlinarith [ht.1]
      have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        have h := (Real.hasDerivAt_log h1.ne').comp t ((hasDerivAt_id t).const_add 1)
        change HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + t)⁻¹ * 1) t at h
        simpa [one_div] using h
      have hd2 : HasDerivAt (fun s => Real.log (A + B * s)) (B / (A + B * t)) t := by
        have h := (Real.hasDerivAt_log h2.ne').comp t (((hasDerivAt_id t).const_mul B).const_add A)
        change HasDerivAt (fun s : ℝ => Real.log (A + B * s)) ((A + B * t)⁻¹ * (B * 1)) t at h
        simpa [div_eq_inv_mul] using h
      have hd3 : HasDerivAt (fun s => Real.log (C + D * s)) (D / (C + D * t)) t := by
        have h := (Real.hasDerivAt_log h3.ne').comp t (((hasDerivAt_id t).const_mul D).const_add C)
        change HasDerivAt (fun s : ℝ => Real.log (C + D * s)) ((C + D * t)⁻¹ * (D * 1)) t at h
        simpa [div_eq_inv_mul] using h
      exact (hd1.sub hd2).sub hd3
    have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖1 / (1 + t) - B / (A + B * t) - D / (C + D * t)‖ ≤ 1 := by
      intro t ht
      have h1 : 0 < 1 + t := by linarith [ht.1]
      have h2 : 0 < A + B * t := by nlinarith [ht.1]
      have h3 : 0 < C + D * t := by nlinarith [ht.1]
      have hB_le : B / (A + B * t) ≤ 1 / (1 + t) := by
        rw [div_le_div_iff₀ h2 h1]; nlinarith
      have hD_le : D / (C + D * t) ≤ 1 / (1 + t) := by
        rw [div_le_div_iff₀ h3 h1]; nlinarith
      have hB_nn : 0 ≤ B / (A + B * t) := by positivity
      have hD_nn : 0 ≤ D / (C + D * t) := by positivity
      have h1_le : 1 / (1 + t) ≤ 1 := by rw [div_le_one h1]; linarith [ht.1]
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound (convex_Icc 0 1) hy hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at hmvt
    have hle : f x - f y ≤ |x - y| := (le_abs_self _).trans hmvt
    rw [← hf_eq x hx, ← hf_eq y hy] at hle
    have hwx := cylWeight_pos hw hx.1
    have hwy := cylWeight_pos hw hy.1
    calc cylWeight w x = Real.exp (Real.log (cylWeight w x)) := (Real.exp_log hwx).symm
      _ ≤ Real.exp (|x - y| + Real.log (cylWeight w y)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp |x - y| * cylWeight w y := by rw [Real.exp_add, Real.exp_log hwy]
  have hasSum_cylWeight_singleton {x : ℝ} (hx : 0 ≤ x) :
      HasSum (fun d : ℕ => cylWeight [d + 1] x) 1 := by
    have hterm : ∀ d : ℕ, cylWeight [d + 1] x =
        (1 + x) * (1 / ((d : ℝ) + 1 + x) - 1 / ((d : ℝ) + 2 + x)) := by
      intro d
      simp only [cylWeight, cylTuple]
      have h1 : (0 : ℝ) < (d : ℝ) + 1 + x := by positivity
      have h2 : (0 : ℝ) < (d : ℝ) + 2 + x := by positivity
      push_cast; field_simp [h1.ne', h2.ne']; ring
    have hpart : ∀ N : ℕ, ∑ d ∈ range N, cylWeight [d + 1] x =
        1 - (1 + x) / ((N : ℝ) + 1 + x) := by
      intro N
      induction N with
      | zero =>
          simp only [Finset.range_zero, sum_empty, Nat.cast_zero, zero_add]
          have h1 : (0 : ℝ) < 1 + x := by linarith
          field_simp [h1.ne']; ring
      | succ N ih =>
          rw [sum_range_succ, ih, hterm N]
          have h1 : (0 : ℝ) < (N : ℝ) + 1 + x := by positivity
          have h2 : (0 : ℝ) < (N : ℝ) + 2 + x := by positivity
          push_cast; field_simp [h1.ne', h2.ne']; ring
    rw [hasSum_iff_tendsto_nat_of_nonneg (f := fun d => cylWeight [d + 1] x) (fun d => (cylWeight_pos (w := [d + 1]) (by simp) hx).le)]
    simp_rw [hpart]
    have ht : Tendsto (fun N : ℕ => (1 + x) / ((N : ℝ) + 1 + x)) atTop (𝓝 0) := by
      apply tendsto_const_nhds.div_atTop
      exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
    simpa using tendsto_const_nhds.sub ht
  have cylMap_append {w₁ w₂ : List ℕ} (h₁ : ∀ d ∈ w₁, 1 ≤ d) (h₂ : ∀ d ∈ w₂, 1 ≤ d)
      {y : ℝ} (hy : 0 ≤ y) :
      cylMap (w₁ ++ w₂) y = cylMap w₁ (cylMap w₂ y) := by
    induction w₁ with
    | nil => simp [cylMap_nil]
    | cons d rest ih =>
        have hd : 1 ≤ d := h₁ d (by simp)
        have hrest : ∀ a ∈ rest, 1 ≤ a := fun a ha => h₁ a (List.mem_cons_of_mem _ ha)
        have hmy_nn : 0 ≤ cylMap w₂ y := by
          have hb := cylTuple_bounds w₂ h₂
          rcases hct : cylTuple w₂ with ⟨p, q, p', q'⟩
          rw [hct] at hb; simp only [cylMap, hct]; positivity
        have hm_app_nn : 0 ≤ cylMap (rest ++ w₂) y := by
          rw [ih hrest]
          have hb := cylTuple_bounds rest hrest
          rcases hct : cylTuple rest with ⟨p, q, p', q'⟩
          rw [hct] at hb; simp only [cylMap, hct]; positivity
        rw [List.cons_append, cylMap_cons hd (fun a ha => by
          rcases List.mem_append.mp ha with h | h; exact hrest a h; exact h₂ a h) hy,
          ih hrest, cylMap_cons hd hrest hmy_nn]
  have cylWeight_append {w₁ w₂ : List ℕ} (h₁ : ∀ d ∈ w₁, 1 ≤ d) (h₂ : ∀ d ∈ w₂, 1 ≤ d)
      {y : ℝ} (hy : 0 ≤ y) :
      cylWeight (w₁ ++ w₂) y = cylWeight w₁ (cylMap w₂ y) * cylWeight w₂ y := by
    induction w₁ with
    | nil =>
        simp only [List.nil_append, cylWeight, cylTuple, Nat.cast_one, Nat.cast_zero, add_zero,
          zero_add, zero_mul, one_mul, mul_one]
        have hpos : 0 < 1 + cylMap w₂ y := by
          have hb := cylTuple_bounds w₂ h₂
          rcases hct : cylTuple w₂ with ⟨p, q, p', q'⟩
          rw [hct] at hb
          have hq : (0 : ℝ) < q := by exact_mod_cast hb.1
          have hnn : 0 ≤ cylMap w₂ y := by simp only [cylMap, hct]; positivity
          linarith
        rw [div_self hpos.ne', one_mul]
    | cons d rest ih =>
        have hd : 1 ≤ d := h₁ d (by simp)
        have hrest : ∀ a ∈ rest, 1 ≤ a := fun a ha => h₁ a (List.mem_cons_of_mem _ ha)
        have hstep : ∀ (u : List ℕ) (z : ℝ), (∀ a ∈ u, 1 ≤ a) → 0 ≤ z →
            cylWeight (d :: u) z = cylWeight [d] (cylMap u z) * cylWeight u z := by
          intro u z hu hz
          have hb := cylTuple_bounds u hu
          rcases hct : cylTuple u with ⟨p, q, p', q'⟩
          rw [hct] at hb
          have hq : (0 : ℝ) < q := by exact_mod_cast hb.1
          have hden1 : 0 < (q : ℝ) + (q' : ℝ) * z := by positivity
          have hden2 : 0 < ((q : ℝ) + p) + ((q' : ℝ) + p') * z := by positivity
          have hden3 : 0 < ((d : ℝ) * q + p) + ((d : ℝ) * q' + p') * z := by
            have : (1 : ℝ) ≤ d := by exact_mod_cast hd
            positivity
          have hden4 : 0 < (((d : ℝ) * q + p) + q) + (((d : ℝ) * q' + p') + q') * z := by
            have : (1 : ℝ) ≤ d := by exact_mod_cast hd
            positivity
          simp only [cylWeight, cylMap, cylTuple, hct]
          push_cast
          field_simp [hden1.ne', hden2.ne', hden3.ne', hden4.ne']
          ring
        have hmy_nn : 0 ≤ cylMap w₂ y := by
          have hb := cylTuple_bounds w₂ h₂
          rcases hct : cylTuple w₂ with ⟨p, q, p', q'⟩
          rw [hct] at hb; simp only [cylMap, hct]; positivity
        rw [List.cons_append, hstep (rest ++ w₂) y (fun a ha => by
            rcases List.mem_append.mp ha with h | h; exact hrest a h; exact h₂ a h) hy,
          cylMap_append hrest h₂ hy, ih hrest, ← mul_assoc, ← hstep rest (cylMap w₂ y) hrest hmy_nn]
  have transferOp_nonneg {g : ℝ → ℝ} (hg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ g x)
      {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 ≤ transferOp g x :=
    tsum_nonneg fun d => mul_nonneg (cylWeight_pos (w := [d + 1]) (by simp) hx.1.le).le
      (hg _ (cylMap_mem_Ioo (w := [d + 1]) (by simp) hx))
  have transferOp_const_one {x : ℝ} (hx : 0 ≤ x) : transferOp (fun _ => 1) x = 1 := by
    simpa [transferOp] using (hasSum_cylWeight_singleton hx).tsum_eq
  have transferOp_summable_of_bounded {g : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
      (hg : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      Summable (fun d : ℕ => cylWeight [d + 1] x * g (cylMap [d + 1] x)) := by
    refine Summable.of_norm_bounded (g := fun d : ℕ => cylWeight [d + 1] x * M)
      ((hasSum_cylWeight_singleton hx.1).summable.mul_right M) fun d => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cylWeight_pos (w := [d + 1]) (by simp) hx.1)]
    have hm : cylMap [d + 1] x ∈ Icc (0 : ℝ) 1 := by
      rw [cylMap_singleton]
      have hd1 : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
      have hden : 0 < ((d + 1 : ℕ) : ℝ) + x := by linarith [hx.1]
      exact ⟨one_div_nonneg.mpr hden.le, (div_le_one hden).mpr (by linarith [hx.1])⟩
    exact mul_le_mul_of_nonneg_left (hg _ hm) (cylWeight_pos (w := [d + 1]) (by simp) hx.1).le
  have cylMap_singleton_mem_Icc (d : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      cylMap [d + 1] x ∈ Icc (0 : ℝ) 1 := by
    rw [cylMap_singleton]
    have hd1 : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
    exact ⟨one_div_nonneg.mpr (by linarith [hx.1]),
      (div_le_one (by linarith [hx.1])).mpr (by linarith [hx.1])⟩
  have transferOp_two_eq {g : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
      (hg : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      transferOp (transferOp g) x =
        ∑' p : ℕ × ℕ, cylWeight [p.1 + 1, p.2 + 1] x * g (cylMap [p.1 + 1, p.2 + 1] x) := by
    have hmap_nn : ∀ d2 : ℕ, 0 ≤ cylMap [d2 + 1] x := fun d2 => by
      rw [cylMap_singleton]
      have hd1 : (1 : ℝ) ≤ (d2 + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d2
      exact one_div_nonneg.mpr (by linarith [hx.1])
    have hF_nn : ∀ p : ℕ × ℕ,
        0 ≤ cylWeight [p.1 + 1] x * cylWeight [p.2 + 1] (cylMap [p.1 + 1] x) := fun p =>
      mul_nonneg (cylWeight_pos (w := [p.1 + 1]) (by simp) hx.1).le (cylWeight_pos (w := [p.2 + 1]) (by simp) (hmap_nn p.1)).le
    have hF_row : ∀ d : ℕ,
        Summable (fun k : ℕ => cylWeight [d + 1] x * cylWeight [k + 1] (cylMap [d + 1] x)) := fun d =>
      (hasSum_cylWeight_singleton (hmap_nn d)).summable.mul_left (cylWeight [d + 1] x)
    have hF_col : Summable (fun d : ℕ =>
        ∑' k : ℕ, cylWeight [d + 1] x * cylWeight [k + 1] (cylMap [d + 1] x)) := by
      have heq : (fun d : ℕ => ∑' k : ℕ, cylWeight [d + 1] x * cylWeight [k + 1] (cylMap [d + 1] x)) =
          fun d : ℕ => cylWeight [d + 1] x := by
        funext d
        rw [tsum_mul_left, (hasSum_cylWeight_singleton (hmap_nn d)).tsum_eq, mul_one]
      rw [heq]; exact (hasSum_cylWeight_singleton hx.1).summable
    have hF_summable : Summable (fun p : ℕ × ℕ =>
        cylWeight [p.1 + 1] x * cylWeight [p.2 + 1] (cylMap [p.1 + 1] x)) :=
      (summable_prod_of_nonneg hF_nn).mpr ⟨hF_row, hF_col⟩
    have hswap_w : Summable (fun p : ℕ × ℕ => cylWeight [p.2 + 1, p.1 + 1] x) := by
      refine hF_summable.congr fun p => ?_
      have hw := cylWeight_append (w₁ := [p.2 + 1]) (w₂ := [p.1 + 1]) (by simp) (by simp) hx.1
      simp only [List.singleton_append] at hw
      rw [hw]; ring
    have hswap : Summable (fun p : ℕ × ℕ =>
        cylWeight [p.2 + 1, p.1 + 1] x * g (cylMap [p.2 + 1, p.1 + 1] x)) := by
      refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ => cylWeight [p.2 + 1, p.1 + 1] x * M)
        (hswap_w.mul_right M) fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cylWeight_pos (w := [p.2 + 1, p.1 + 1]) (by simp) hx.1)]
      have hm : cylMap [p.2 + 1, p.1 + 1] x ∈ Icc (0 : ℝ) 1 := by
        rw [cylMap_cons (d := p.2 + 1) (w := [p.1 + 1]) (Nat.succ_pos _) (by simp) hx.1]
        exact cylMap_singleton_mem_Icc p.2 (cylMap_singleton_mem_Icc p.1 hx)
      exact mul_le_mul_of_nonneg_left (hg _ hm) (cylWeight_pos (w := [p.2 + 1, p.1 + 1]) (by simp) hx.1).le
    have heq_t : ∑' p : ℕ × ℕ, cylWeight [p.1 + 1, p.2 + 1] x * g (cylMap [p.1 + 1, p.2 + 1] x) =
        ∑' p : ℕ × ℕ, cylWeight [p.2 + 1, p.1 + 1] x * g (cylMap [p.2 + 1, p.1 + 1] x) :=
      (Equiv.prodComm ℕ ℕ).tsum_eq
        (fun p : ℕ × ℕ => cylWeight [p.2 + 1, p.1 + 1] x * g (cylMap [p.2 + 1, p.1 + 1] x))
    rw [heq_t, hswap.tsum_prod]
    simp only [transferOp]
    refine tsum_congr fun d2 => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun d1 => ?_
    have hw := cylWeight_append (w₁ := [d1 + 1]) (w₂ := [d2 + 1]) (by simp) (by simp) hx.1
    have hm := cylMap_append (w₁ := [d1 + 1]) (w₂ := [d2 + 1]) (by simp) (by simp) hx.1
    simp only [List.singleton_append] at hw hm
    rw [hw, hm]; ring
  have lintegral_transferOp_mul (g h : ℝ → ℝ≥0∞) (hg : Measurable g) (hh : Measurable h) :
      ∫⁻ x in Ioo (0 : ℝ) 1,
        (∑' d : ℕ, ENNReal.ofReal (cylWeight [d + 1] x) * g (cylMap [d + 1] x)) * h x
        ∂gaussMeasure =
      ∫⁻ x in Ioo (0 : ℝ) 1, g x * h (gaussMap x) ∂gaussMeasure := by
    have hpart_ae : (⋃ d : ℕ, Ioo (1 / ((d : ℝ) + 2)) (1 / ((d : ℝ) + 1))) =ᵐ[volume] Ioo (0 : ℝ) 1 := by
      refine EventuallyEq.symm ?_
      have hsub : (⋃ d : ℕ, Ioo (1 / ((d : ℝ) + 2)) (1 / ((d : ℝ) + 1))) ⊆ Ioo (0 : ℝ) 1 := by
        refine iUnion_subset fun d x hx => ⟨lt_trans (by positivity) hx.1, lt_of_lt_of_le hx.2 ?_⟩
        exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) d])
      have hdiff : Ioo (0 : ℝ) 1 \ (⋃ d : ℕ, Ioo (1 / ((d : ℝ) + 2)) (1 / ((d : ℝ) + 1))) ⊆
          Set.range (fun d : ℕ => 1 / ((d : ℝ) + 2)) := by
        intro x hx
        rcases hx with ⟨⟨hx0, hx1⟩, hnot⟩
        set d : ℕ := ⌊1 / x⌋₊ - 1
        have h1x : (1 : ℝ) < 1 / x := (one_lt_div hx0).mpr hx1
        have hfl1 : 1 ≤ ⌊1 / x⌋₊ := Nat.floor_pos.mpr h1x.le
        have hlo : (d : ℝ) + 1 ≤ 1 / x := by
          have := Nat.floor_le (by positivity : 0 ≤ 1 / x)
          have : (d : ℝ) + 1 = (⌊1 / x⌋₊ : ℝ) := by exact_mod_cast (by omega : d + 1 = ⌊1 / x⌋₊)
          linarith
        have hhi : 1 / x < (d : ℝ) + 2 := by
          have := Nat.lt_floor_add_one (1 / x)
          have : (d : ℝ) + 2 = (⌊1 / x⌋₊ : ℝ) + 1 := by exact_mod_cast (by omega : d + 2 = ⌊1 / x⌋₊ + 1)
          linarith
        have hle_eq : (d : ℝ) + 1 = 1 / x := by
          by_contra hne
          have hlt1 : (d : ℝ) + 1 < 1 / x := lt_of_le_of_ne hlo hne
          apply hnot
          refine mem_iUnion.mpr ⟨d, ?_, ?_⟩
          · exact (div_lt_iff₀ (by positivity)).mpr (by
              have := (div_lt_iff₀ hx0).mp hhi; linarith)
          · exact (lt_div_iff₀ (by positivity)).mpr (by
              have := (lt_div_iff₀ hx0).mp hlt1; linarith)
        have hd1 : 1 ≤ d := by
          by_contra hz
          have : d = 0 := by omega
          rw [this] at hle_eq; simp at hle_eq; linarith
        refine ⟨d - 1, ?_⟩
        dsimp only
        have : ((d - 1 : ℕ) : ℝ) + 2 = (d : ℝ) + 1 := by exact_mod_cast (by omega : d - 1 + 2 = d + 1)
        rw [this, hle_eq]; field_simp [hx0.ne']
      exact ae_eq_set.mpr ⟨by
        have hcnt : (Set.range fun d : ℕ => 1 / ((d : ℝ) + 2)).Countable := Set.countable_range _
        exact measure_mono_null hdiff (hcnt.measure_zero volume),
        by rw [Set.sdiff_eq_empty.mpr hsub]; simp⟩
    have hgd_meas : Measurable (fun x : ℝ => ENNReal.ofReal (gaussDensity x)) := by
      dsimp only [gaussDensity]; exact ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.add measurable_id).inv)
    have hdisj : Pairwise (Function.onFun Disjoint fun d : ℕ => Ioo (1 / ((d : ℝ) + 2)) (1 / ((d : ℝ) + 1))) := by
      intro d1 d2 hne
      refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
      rcases lt_or_gt_of_ne hne with h | h
      · have : (d1 : ℝ) + 2 ≤ (d2 : ℝ) + 1 := by exact_mod_cast (by omega : d1 + 2 ≤ d2 + 1)
        have hle : 1 / ((d2 : ℝ) + 1) ≤ 1 / ((d1 : ℝ) + 2) :=
          one_div_le_one_div_of_le (by positivity) this
        linarith [hx1.1, hx2.2]
      · have : (d2 : ℝ) + 2 ≤ (d1 : ℝ) + 1 := by exact_mod_cast (by omega : d2 + 2 ≤ d1 + 1)
        have hle : 1 / ((d1 : ℝ) + 1) ≤ 1 / ((d2 : ℝ) + 2) :=
          one_div_le_one_div_of_le (by positivity) this
        linarith [hx2.1, hx1.2]
    have hsum_meas : ∀ d : ℕ, Measurable (fun x : ℝ =>
        ENNReal.ofReal (cylWeight [d + 1] x) * g (cylMap [d + 1] x)) := by
      intro d
      have hcm : Measurable (cylMap [d + 1]) := by
        have : cylMap [d + 1] = fun x : ℝ => 1 / ((d + 1 : ℕ) + x) := funext (cylMap_singleton _)
        rw [this]; fun_prop
      have hcw : Measurable (cylWeight [d + 1]) := by
        have : cylWeight [d + 1] = fun x : ℝ =>
            (1 + x) / ((((d + 1 : ℕ) : ℝ) + 1 + (1 + 0) * x) * (((d + 1 : ℕ) : ℝ) + 1 * x)) :=
          funext fun x => by simp [cylWeight, cylTuple]
        rw [this]; fun_prop
      exact (ENNReal.measurable_ofReal.comp hcw).mul (hg.comp hcm)
    dsimp only [gaussMeasure]
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hgd_meas
        (g := fun x => (∑' d : ℕ, ENNReal.ofReal (cylWeight [d + 1] x) * g (cylMap [d + 1] x)) * h x)
        ((Measurable.tsum hsum_meas).mul hh) measurableSet_Ioo]
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hgd_meas
        (g := fun x => g x * h (gaussMap x))
        (hg.mul (hh.comp (measurable_fract.comp (measurable_const.div measurable_id))))
        measurableSet_Ioo]
    have hLHS : ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (gaussDensity x) *
          ((∑' d : ℕ, ENNReal.ofReal (cylWeight [d + 1] x) * g (cylMap [d + 1] x)) * h x) =
        ∑' d : ℕ, ∫⁻ y in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (gaussDensity y * cylWeight [d + 1] y) * g (cylMap [d + 1] y) * h y := by
      have heq : ∀ x ∈ Ioo (0 : ℝ) 1,
          ENNReal.ofReal (gaussDensity x) *
            ((∑' d : ℕ, ENNReal.ofReal (cylWeight [d + 1] x) * g (cylMap [d + 1] x)) * h x) =
          ∑' d : ℕ, ENNReal.ofReal (gaussDensity x * cylWeight [d + 1] x) * g (cylMap [d + 1] x) * h x := by
        intro x hx
        rw [← mul_assoc, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun d => ?_
        rw [ENNReal.ofReal_mul (gaussDensity_pos hx.1.le).le]; ring
      rw [setLIntegral_congr_fun measurableSet_Ioo heq]
      exact lintegral_tsum fun d =>
        ((ENNReal.measurable_ofReal.comp (by
          have : (fun y : ℝ => gaussDensity y * cylWeight [d + 1] y) = fun y : ℝ =>
              (Real.log 2)⁻¹ * (1 + y)⁻¹ *
                ((1 + y) / ((((d + 1 : ℕ) : ℝ) + 1 + (1 + 0) * y) * (((d + 1 : ℕ) : ℝ) + 1 * y))) :=
            funext fun y => by simp [gaussDensity, cylWeight, cylTuple]
          rw [this]; fun_prop)).mul
          (hg.comp (by
            have : cylMap [d + 1] = fun y : ℝ => 1 / ((d + 1 : ℕ) + y) := funext (cylMap_singleton _)
            rw [this]; fun_prop))).mul hh
        |>.aemeasurable
    have hRHS : ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (gaussDensity x) * (g x * h (gaussMap x)) =
        ∑' d : ℕ, ∫⁻ x in Ioo (1 / ((d : ℝ) + 2)) (1 / ((d : ℝ) + 1)),
          ENNReal.ofReal (gaussDensity x) * (g x * h (gaussMap x)) := by
      rw [← setLIntegral_congr hpart_ae]
      exact lintegral_iUnion (fun d => measurableSet_Ioo) hdisj _
    rw [Measure.restrict_restrict measurableSet_Ioo, Set.inter_self]
    change ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (gaussDensity x) *
        ((∑' d : ℕ, ENNReal.ofReal (cylWeight [d + 1] x) * g (cylMap [d + 1] x)) * h x) =
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (gaussDensity x) * (g x * h (gaussMap x))
    rw [hLHS, hRHS]
    refine tsum_congr fun d => ?_
    have himg : cylMap [d + 1] '' Ioo (0 : ℝ) 1 = Ioo (1 / ((d : ℝ) + 2)) (1 / ((d : ℝ) + 1)) := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        simp only [cylMap_singleton]; push_cast
        exact ⟨one_div_lt_one_div_of_lt (by linarith [hy.1]) (by linarith [hy.2]),
          one_div_lt_one_div_of_lt (by positivity) (by linarith [hy.1])⟩
      · intro hx
        refine ⟨1 / x - ((d : ℝ) + 1), ?_, ?_⟩
        · have hx0 : 0 < x := lt_trans (by positivity) hx.1
          have h1 : (d : ℝ) + 1 < 1 / x := (lt_div_iff₀ hx0).mpr (by
            have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)).mp hx.2; linarith)
          have h2 : 1 / x < (d : ℝ) + 2 := (div_lt_iff₀ hx0).mpr (by
            have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 2)).mp hx.1; linarith)
          exact ⟨by linarith, by linarith⟩
        · have hx0 : 0 < x := lt_trans (by positivity) hx.1
          simp only [cylMap_singleton]; push_cast
          have : (d : ℝ) + 1 + (1 / x - ((d : ℝ) + 1)) = 1 / x := by ring
          rw [this]; field_simp [hx0.ne']
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (f := cylMap [d + 1]) (f' := fun y : ℝ => -(1 / (((d : ℝ) + 1 + y) ^ 2)))
      (fun y hy => by
        have hpos : 0 < (d : ℝ) + 1 + y := by linarith [hy.1]
        have h1 := ((hasDerivAt_id y).const_add ((d : ℝ) + 1)).inv hpos.ne'
        have h2 : cylMap [d + 1] = fun t : ℝ => ((d : ℝ) + 1 + t)⁻¹ := by
          funext t; rw [cylMap_singleton, one_div]; push_cast; rfl
        rw [h2]
        have h1' : HasDerivWithinAt (fun t : ℝ => ((d : ℝ) + 1 + t)⁻¹) (-(1 / ((d : ℝ) + 1 + y) ^ 2)) (Ioo 0 1) y := by
          have ht := h1.hasDerivWithinAt (s := Ioo 0 1)
          exact ht.congr_deriv (by simp only [id_eq]; ring)
        exact h1')
      (fun a ha b hb hab => by
        simp only [cylMap_singleton] at hab; push_cast at hab
        have ha1 : 0 < (d : ℝ) + 1 + a := by linarith [ha.1]
        have hb1 : 0 < (d : ℝ) + 1 + b := by linarith [hb.1]
        have := congrArg (fun t => t⁻¹) hab
        field_simp [ha1.ne', hb1.ne'] at this; linarith)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    have hgm : gaussMap (cylMap [d + 1] y) = y := by
      simp only [gaussMap, cylMap_singleton]; push_cast
      have hpos : 0 < (d : ℝ) + 1 + y := by linarith [hy.1]
      rw [show 1 / (1 / ((d : ℝ) + 1 + y)) = (((d + 1 : ℕ) : ℤ) : ℝ) + y by
        push_cast; field_simp [hpos.ne']]
      rw [add_comm, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hy.1.le, hy.2⟩]
    have hjac : |-(1 / (((d : ℝ) + 1 + y) ^ 2))| * gaussDensity (cylMap [d + 1] y) =
        gaussDensity y * cylWeight [d + 1] y := by
      have h1 : 0 < (d : ℝ) + 1 + y := by linarith [hy.1]
      have h2 : 0 < (d : ℝ) + 2 + y := by linarith [hy.1]
      have h3 : 0 < 1 + y := by linarith [hy.1]
      rw [abs_neg, abs_of_pos (by positivity)]
      simp only [gaussDensity, cylMap_singleton, cylWeight, cylTuple]
      push_cast
      rw [show (1 : ℝ) + 1 / ((d : ℝ) + 1 + y) = ((d : ℝ) + 2 + y) / ((d : ℝ) + 1 + y) by
          field_simp [h1.ne']; ring,
        show ((d : ℝ) + 1) * 1 + 0 + 1 + (((d : ℝ) + 1) * 0 + 1 + 0) * y = (d : ℝ) + 2 + y by ring,
        show ((d : ℝ) + 1) * 1 + 0 + (((d : ℝ) + 1) * 0 + 1) * y = (d : ℝ) + 1 + y by ring]
      field_simp [h1.ne', h2.ne', h3.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    rw [hgm, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), hjac]
  have InCone2_bounds {g : ℝ → ℝ} (hg : InCone2 g) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      Real.exp (-2) ≤ g x ∧ g x ≤ Real.exp 2 := by
    have hle_all : ∀ y ∈ Icc (0 : ℝ) 1, g x ≤ Real.exp 2 * g y := fun y hy => by
      have hd : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      calc g x ≤ Real.exp (2 * |x - y|) * g y := hg.2.2.2 x hx y hy
        _ ≤ Real.exp 2 * g y := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (hg.1 y hy).le
    have hge_all : ∀ y ∈ Icc (0 : ℝ) 1, g y ≤ Real.exp 2 * g x := fun y hy => by
      have hd : |y - x| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1, hx.2], by linarith [hy.2, hx.1]⟩
      calc g y ≤ Real.exp (2 * |y - x|) * g x := hg.2.2.2 y hy x hx
        _ ≤ Real.exp 2 * g x := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (hg.1 x hx).le
    have hint_g : Integrable g gaussMeasure := by
      refine Integrable.of_bound hg.2.1.aestronglyMeasurable (Real.exp 2 * g x) ?_
      filter_upwards [ae_mem_Ioo_gaussMeasure] with y hy
      rw [Real.norm_eq_abs, abs_of_pos (hg.1 y (Ioo_subset_Icc_self hy))]
      exact hge_all y (Ioo_subset_Icc_self hy)
    constructor
    · have h1 : 1 ≤ Real.exp 2 * g x := by
        rw [← hg.2.2.1]
        calc ∫ y, g y ∂gaussMeasure ≤ ∫ _, Real.exp 2 * g x ∂gaussMeasure := by
              refine integral_mono_ae hint_g (integrable_const _) ?_
              filter_upwards [ae_mem_Ioo_gaussMeasure] with y hy
              exact hge_all y (Ioo_subset_Icc_self hy)
          _ = Real.exp 2 * g x := by simp
      calc Real.exp (-2) = Real.exp (-2) * 1 := (mul_one _).symm
        _ ≤ Real.exp (-2) * (Real.exp 2 * g x) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = (Real.exp (-2) * Real.exp 2) * g x := (mul_assoc _ _ _).symm
        _ = g x := by rw [← Real.exp_add]; simp
    · have h1 : g x ≤ Real.exp 2 * 1 := by
        rw [← hg.2.2.1, ← integral_const_mul]
        calc g x = ∫ _, g x ∂gaussMeasure := by simp
          _ ≤ ∫ y, Real.exp 2 * g y ∂gaussMeasure := by
              refine integral_mono_ae (integrable_const _) (hint_g.const_mul _) ?_
              filter_upwards [ae_mem_Ioo_gaussMeasure] with y hy
              exact hle_all y (Ioo_subset_Icc_self hy)
      linarith
  have doeblin_exp_ineq {u : ℝ} (hu : 0 ≤ u) :
      (4 / 3 : ℝ) * (Real.exp ((3 / 2 : ℝ) * u) - 1) ≤ Real.exp (2 * u) - 1 := by
    let f : ℝ → ℝ := fun t => (Real.exp (2 * t) - 1) - (4 / 3 : ℝ) * (Real.exp ((3 / 2 : ℝ) * t) - 1)
    have hf0 : f 0 = 0 := by simp [f]
    have hderiv : ∀ t : ℝ, HasDerivAt f (2 * Real.exp (2 * t) - 2 * Real.exp ((3 / 2 : ℝ) * t)) t := by
      intro t
      have hd1 : HasDerivAt (fun s => Real.exp (2 * s) - 1) (2 * Real.exp (2 * t)) t := by
        simpa [mul_comm] using ((Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).sub_const 1
      have hd2 : HasDerivAt (fun s => Real.exp ((3 / 2 : ℝ) * s) - 1) ((3 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * t)) t := by
        simpa [mul_comm] using ((Real.hasDerivAt_exp ((3 / 2 : ℝ) * t)).comp t ((hasDerivAt_id t).const_mul (3 / 2 : ℝ))).sub_const 1
      have h := hd1.sub (hd2.const_mul (4 / 3 : ℝ))
      change HasDerivAt f (2 * Real.exp (2 * t) - 4 / 3 * (3 / 2 * Real.exp (3 / 2 * t))) t at h
      convert h using 1; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hderiv t).deriv]
          rw [interior_Ici] at ht
          have : (3 / 2 : ℝ) * t ≤ 2 * t := by linarith [ht.out]
          linarith [Real.exp_le_exp.mpr this])
    have hle : f 0 ≤ f u := hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) hu hu
    rw [hf0] at hle
    dsimp [f] at hle; linarith
  have gaussDelta_pos : 0 < gaussDelta := by simp only [gaussDelta]; positivity
  have gaussDelta_lt_one : gaussDelta < 1 := by
    simp only [gaussDelta]
    have h : Real.exp (-3 / 2 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have measurable_cylMap (w : List ℕ) : Measurable (cylMap w) := by
    have : cylMap w = fun y =>
        (((cylTuple w).1 : ℝ) + ((cylTuple w).2.2.1 : ℝ) * y) /
        (((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ) * y) := by
      funext y; simp only [cylMap]
    rw [this]; fun_prop
  have measurable_cylWeight (w : List ℕ) : Measurable (cylWeight w) := by
    have : cylWeight w = fun y =>
        (1 + y) /
        ((((cylTuple w).2.1 + (cylTuple w).1 : ℝ) + ((cylTuple w).2.2.2 + (cylTuple w).2.2.1 : ℝ) * y) *
         (((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ) * y)) := by
      funext y; simp only [cylWeight]
    rw [this]; fun_prop
  have measurable_gaussMap : Measurable gaussMap :=
    measurable_fract.comp (measurable_const.div measurable_id)
  have measurable_transferOp {g : ℝ → ℝ} (hg : Measurable g) : Measurable (transferOp g) :=
    Measurable.tsum fun d => (measurable_cylWeight [d + 1]).mul (hg.comp (measurable_cylMap [d + 1]))
  let rec measurable_transferOp_iter {g : ℝ → ℝ} (hg : Measurable g) :
      ∀ m : ℕ, Measurable (transferOp^[m] g)
    | 0 => hg
    | m + 1 => by rw [Function.iterate_succ_apply']; exact measurable_transferOp (measurable_transferOp_iter hg m)
  have transferOp_abs_le {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
      (hgb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      |transferOp g x| ≤ M := by
    have hs := transferOp_summable_of_bounded hM hgb hx
    dsimp only [transferOp]
    calc |∑' d : ℕ, cylWeight [d + 1] x * g (cylMap [d + 1] x)|
        ≤ ∑' d : ℕ, |cylWeight [d + 1] x * g (cylMap [d + 1] x)| :=
          norm_tsum_le_tsum_norm hs.norm
      _ ≤ ∑' d : ℕ, cylWeight [d + 1] x * M :=
          Summable.tsum_le_tsum (fun d => by
            rw [abs_mul, abs_of_pos (cylWeight_pos (w := [d + 1]) (by simp) hx.1)]
            exact mul_le_mul_of_nonneg_left (hgb _ (cylMap_singleton_mem_Icc d hx))
              (cylWeight_pos (w := [d + 1]) (by simp) hx.1).le) hs.norm
            ((hasSum_cylWeight_singleton hx.1).summable.mul_right M)
      _ = M := by rw [tsum_mul_right, (hasSum_cylWeight_singleton hx.1).tsum_eq, one_mul]
  let rec transferOp_iter_abs_le {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
      (hgb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M) :
      ∀ m : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, |transferOp^[m] g x| ≤ M
    | 0, x, hx => hgb x hx
    | m + 1, x, hx => by
        rw [Function.iterate_succ_apply']
        exact transferOp_abs_le hM (transferOp_iter_abs_le hM hgb m) hx
  have transferOp_duality_nonneg {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
      (hg0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x) (hh0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x)
      (hgM : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ M)
      (hhM : ∃ N : ℝ, 0 ≤ N ∧ ∀ x ∈ Icc (0 : ℝ) 1, h x ≤ N) :
      ∫ x, transferOp g x * h x ∂gaussMeasure = ∫ x, g x * h (gaussMap x) ∂gaussMeasure := by
    rcases hgM with ⟨M, hM, hgb⟩
    rcases hhM with ⟨N, hN, hhb⟩
    have hl := lintegral_transferOp_mul (fun x => ENNReal.ofReal (g x)) (fun x => ENNReal.ofReal (h x))
      (ENNReal.measurable_ofReal.comp hg) (ENNReal.measurable_ofReal.comp hh)
    have hrestr : gaussMeasure.restrict (Ioo (0 : ℝ) 1) = gaussMeasure := by
      rw [Measure.restrict_eq_self_of_ae_mem ae_mem_Ioo_gaussMeasure]
    simp only [hrestr] at hl
    have hL_eq : ∫⁻ x, (∑' d : ℕ, ENNReal.ofReal (cylWeight [d + 1] x) * ENNReal.ofReal (g (cylMap [d + 1] x))) *
          ENNReal.ofReal (h x) ∂gaussMeasure =
        ∫⁻ x, ENNReal.ofReal (transferOp g x * h x) ∂gaussMeasure := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
      have hxc := Ioo_subset_Icc_self hx
      have hsum := transferOp_summable_of_bounded hM (fun y hy => by
        rw [abs_of_nonneg (hg0 y hy)]; exact hgb y hy) hxc
      rw [ENNReal.ofReal_mul (transferOp_nonneg (fun y hy => hg0 y (Ioo_subset_Icc_self hy)) hx)]
      congr 1
      dsimp only [transferOp]; rw [ENNReal.ofReal_tsum_of_nonneg
        (fun d => mul_nonneg (cylWeight_pos (w := [d + 1]) (by simp) hx.1.le).le
          (hg0 _ (Ioo_subset_Icc_self (cylMap_mem_Ioo (w := [d + 1]) (by simp) hx)))) hsum]
      refine tsum_congr fun d => ?_
      rw [ENNReal.ofReal_mul (cylWeight_pos (w := [d + 1]) (by simp) hx.1.le).le]
    have hR_eq : ∫⁻ x, ENNReal.ofReal (g x) * ENNReal.ofReal (h (gaussMap x)) ∂gaussMeasure =
        ∫⁻ x, ENNReal.ofReal (g x * h (gaussMap x)) ∂gaussMeasure := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
      exact (ENNReal.ofReal_mul (hg0 x (Ioo_subset_Icc_self hx))).symm
    rw [hL_eq, hR_eq] at hl
    have hP_bd : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ transferOp g x ∧ transferOp g x ≤ M := by
      intro x hx
      have hsum := transferOp_summable_of_bounded hM (fun y hy => by
        rw [abs_of_nonneg (hg0 y hy)]; exact hgb y hy) hx
      constructor
      · exact tsum_nonneg fun d => mul_nonneg (cylWeight_pos (w := [d + 1]) (by simp) hx.1).le
          (hg0 _ (by
            rw [cylMap_singleton]
            have hd1 : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
            exact ⟨one_div_nonneg.mpr (by linarith [hx.1]),
              (div_le_one (by linarith [hx.1])).mpr (by linarith [hx.1])⟩))
      · calc transferOp g x ≤ ∑' d : ℕ, cylWeight [d + 1] x * M :=
              Summable.tsum_le_tsum (fun d => mul_le_mul_of_nonneg_left (hgb _ (by
                rw [cylMap_singleton]
                have hd1 : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
                exact ⟨one_div_nonneg.mpr (by linarith [hx.1]),
                  (div_le_one (by linarith [hx.1])).mpr (by linarith [hx.1])⟩))
                (cylWeight_pos (w := [d + 1]) (by simp) hx.1).le) hsum
                ((hasSum_cylWeight_singleton hx.1).summable.mul_right M)
          _ = (∑' d : ℕ, cylWeight [d + 1] x) * M := tsum_mul_right
          _ = M := by rw [(hasSum_cylWeight_singleton hx.1).tsum_eq, one_mul]
    have hint_L : Integrable (fun x => transferOp g x * h x) gaussMeasure := by
      refine Integrable.of_bound ((measurable_transferOp hg).mul hh).aestronglyMeasurable (M * N) ?_
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
      have ⟨hp0, hpM⟩ := hP_bd x (Ioo_subset_Icc_self hx)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp0 (hh0 x (Ioo_subset_Icc_self hx)))]
      exact mul_le_mul hpM (hhb x (Ioo_subset_Icc_self hx)) (hh0 x (Ioo_subset_Icc_self hx)) hM
    have hint_R : Integrable (fun x => g x * h (gaussMap x)) gaussMeasure := by
      refine Integrable.of_bound (hg.mul (hh.comp measurable_gaussMap)).aestronglyMeasurable (M * N) ?_
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
      have hgx : gaussMap x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 x (Ioo_subset_Icc_self hx)) (hh0 _ hgx))]
      exact mul_le_mul (hgb x (Ioo_subset_Icc_self hx)) (hhb _ hgx) (hh0 _ hgx) hM
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_L (by
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
      exact mul_nonneg (hP_bd x (Ioo_subset_Icc_self hx)).1 (hh0 x (Ioo_subset_Icc_self hx)))
    have h2 := ofReal_integral_eq_lintegral_ofReal hint_R (by
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
      exact mul_nonneg (hg0 x (Ioo_subset_Icc_self hx))
        (hh0 _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩))
    rw [← h1, ← h2] at hl
    have hnn1 : 0 ≤ ∫ x, transferOp g x * h x ∂gaussMeasure := integral_nonneg_of_ae (by
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
      exact mul_nonneg (hP_bd x (Ioo_subset_Icc_self hx)).1 (hh0 x (Ioo_subset_Icc_self hx)))
    have hnn2 : 0 ≤ ∫ x, g x * h (gaussMap x) ∂gaussMeasure := integral_nonneg_of_ae (by
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
      exact mul_nonneg (hg0 x (Ioo_subset_Icc_self hx))
        (hh0 _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩))
    exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hl
  have transferOp_integral_nonneg {g : ℝ → ℝ} (hg : Measurable g)
      (hg0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x)
      (hgM : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ M) :
      ∫ x, transferOp g x ∂gaussMeasure = ∫ x, g x ∂gaussMeasure := by
    simpa using transferOp_duality_nonneg hg measurable_const hg0 (fun _ _ => zero_le_one)
      hgM ⟨1, zero_le_one, fun _ _ => le_rfl⟩
  have gaussMap_measurePreserving : MeasurePreserving gaussMap gaussMeasure gaussMeasure := by
    refine ⟨measurable_gaussMap, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply measurable_gaussMap hs]
    have hl := lintegral_transferOp_mul (fun _ => 1) (s.indicator fun _ => 1)
      measurable_const (measurable_const.indicator hs)
    have hrestr : gaussMeasure.restrict (Ioo (0 : ℝ) 1) = gaussMeasure :=
      Measure.restrict_eq_self_of_ae_mem ae_mem_Ioo_gaussMeasure
    simp only [hrestr] at hl
    have hL : ∫⁻ x, (∑' d : ℕ, ENNReal.ofReal (cylWeight [d + 1] x) * 1) *
          s.indicator (fun _ => 1) x ∂gaussMeasure = gaussMeasure s := by
      have heq : ∀ᵐ x ∂gaussMeasure,
          (∑' d : ℕ, ENNReal.ofReal (cylWeight [d + 1] x) * 1) * s.indicator (fun _ => 1) x =
            s.indicator (fun _ => 1) x := by
        filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
        have hs1 := hasSum_cylWeight_singleton hx.1.le
        simp only [mul_one]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun d => (cylWeight_pos (w := [d + 1]) (by simp) hx.1.le).le) hs1.summable,
          hs1.tsum_eq, ENNReal.ofReal_one, one_mul]
      rw [lintegral_congr_ae heq]
      simpa only [Pi.one_def] using lintegral_indicator_one (μ := gaussMeasure) hs
    have hR : ∫⁻ x, 1 * s.indicator (fun _ => 1) (gaussMap x) ∂gaussMeasure =
        gaussMeasure (gaussMap ⁻¹' s) := by
      have heq : (fun x => (1 : ℝ≥0∞) * s.indicator (fun _ => 1) (gaussMap x)) =
          (gaussMap ⁻¹' s).indicator (fun _ => 1) := by
        funext x; by_cases h : gaussMap x ∈ s <;> simp [Set.indicator, h]
      rw [heq]
      simpa only [Pi.one_def] using lintegral_indicator_one (μ := gaussMeasure) (measurable_gaussMap hs)
    rw [hL, hR] at hl; exact hl.symm
  have transferOp_duality_real {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
      {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
      (hgb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N) :
      ∫ x, transferOp g x * h x ∂gaussMeasure = ∫ x, g x * h (gaussMap x) ∂gaussMeasure := by
    have hg_add : ∀ x ∈ Icc (0 : ℝ) 1, transferOp (fun y => g y + M) x = transferOp g x + M := by
      intro x hx
      simp only [transferOp]
      have h1 := transferOp_summable_of_bounded hM hgb hx
      have h2 := (hasSum_cylWeight_singleton hx.1).summable.mul_right M
      rw [show (fun d : ℕ => cylWeight [d + 1] x * (g (cylMap [d + 1] x) + M)) =
          fun d : ℕ => cylWeight [d + 1] x * g (cylMap [d + 1] x) + cylWeight [d + 1] x * M from
        funext fun d => by ring, h1.tsum_add h2, tsum_mul_right,
        (hasSum_cylWeight_singleton hx.1).tsum_eq, one_mul]
    have hd_MN := transferOp_duality_nonneg (hg.add_const M) (hh.add_const N)
      (fun x hx => by linarith [(abs_le.mp (hgb x hx)).1])
      (fun x hx => by linarith [(abs_le.mp (hhb x hx)).1])
      ⟨2 * M, by linarith, fun x hx => by linarith [(abs_le.mp (hgb x hx)).2]⟩
      ⟨2 * N, by linarith, fun x hx => by linarith [(abs_le.mp (hhb x hx)).2]⟩
    have hd_M := transferOp_duality_nonneg (hg.add_const M) measurable_const
      (fun x hx => by linarith [(abs_le.mp (hgb x hx)).1])
      (fun _ _ => hN)
      ⟨2 * M, by linarith, fun x hx => by linarith [(abs_le.mp (hgb x hx)).2]⟩
      ⟨N, hN, fun _ _ => le_rfl⟩
    have hd_N := transferOp_duality_nonneg measurable_const (hh.add_const N)
      (fun _ _ => hM)
      (fun x hx => by linarith [(abs_le.mp (hhb x hx)).1])
      ⟨M, hM, fun _ _ => le_rfl⟩
      ⟨2 * N, by linarith, fun x hx => by linarith [(abs_le.mp (hhb x hx)).2]⟩
    have hd_0 := transferOp_duality_nonneg measurable_const measurable_const
      (fun _ _ => hM) (fun _ _ => hN) ⟨M, hM, fun _ _ => le_rfl⟩ ⟨N, hN, fun _ _ => le_rfl⟩
    have hint_P : Integrable (fun x => transferOp g x) gaussMeasure := by
      refine Integrable.of_bound (measurable_transferOp hg).aestronglyMeasurable M ?_
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
      have hs := transferOp_summable_of_bounded hM hgb (Ioo_subset_Icc_self hx)
      rw [Real.norm_eq_abs]; dsimp only [transferOp]
      calc |∑' d : ℕ, cylWeight [d + 1] x * g (cylMap [d + 1] x)|
          ≤ ∑' d : ℕ, |cylWeight [d + 1] x * g (cylMap [d + 1] x)| :=
            norm_tsum_le_tsum_norm hs.norm
        _ ≤ ∑' d : ℕ, cylWeight [d + 1] x * M :=
            Summable.tsum_le_tsum (fun d => by
              rw [abs_mul, abs_of_pos (cylWeight_pos (w := [d + 1]) (by simp) hx.1.le)]
              exact mul_le_mul_of_nonneg_left (hgb _ (Ioo_subset_Icc_self (cylMap_mem_Ioo (w := [d + 1]) (by simp) hx)))
                (cylWeight_pos (w := [d + 1]) (by simp) hx.1.le).le) hs.norm
              ((hasSum_cylWeight_singleton hx.1.le).summable.mul_right M)
        _ = M := by rw [tsum_mul_right, (hasSum_cylWeight_singleton hx.1.le).tsum_eq, one_mul]
    have hint_Ph : Integrable (fun x => transferOp g x * h x) gaussMeasure := by
      refine Integrable.of_bound ((measurable_transferOp hg).mul hh).aestronglyMeasurable (M * N) ?_
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
      have hs := transferOp_summable_of_bounded hM hgb (Ioo_subset_Icc_self hx)
      have hPb : |transferOp g x| ≤ M := by
        dsimp only [transferOp]
        calc |∑' d : ℕ, cylWeight [d + 1] x * g (cylMap [d + 1] x)|
            ≤ ∑' d : ℕ, |cylWeight [d + 1] x * g (cylMap [d + 1] x)| :=
              norm_tsum_le_tsum_norm hs.norm
          _ ≤ ∑' d : ℕ, cylWeight [d + 1] x * M :=
              Summable.tsum_le_tsum (fun d => by
                rw [abs_mul, abs_of_pos (cylWeight_pos (w := [d + 1]) (by simp) hx.1.le)]
                exact mul_le_mul_of_nonneg_left (hgb _ (Ioo_subset_Icc_self (cylMap_mem_Ioo (w := [d + 1]) (by simp) hx)))
                  (cylWeight_pos (w := [d + 1]) (by simp) hx.1.le).le) hs.norm
                ((hasSum_cylWeight_singleton hx.1.le).summable.mul_right M)
          _ = M := by rw [tsum_mul_right, (hasSum_cylWeight_singleton hx.1.le).tsum_eq, one_mul]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hPb (hhb x (Ioo_subset_Icc_self hx)) (abs_nonneg _) hM
    have hint_g : Integrable g gaussMeasure := Integrable.of_bound hg.aestronglyMeasurable M (by
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; rw [Real.norm_eq_abs]; exact hgb x (Ioo_subset_Icc_self hx))
    have hint_h : Integrable h gaussMeasure := Integrable.of_bound hh.aestronglyMeasurable N (by
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; rw [Real.norm_eq_abs]; exact hhb x (Ioo_subset_Icc_self hx))
    have hint_hT : Integrable (fun x => h (gaussMap x)) gaussMeasure :=
      Integrable.of_bound (hh.comp measurable_gaussMap).aestronglyMeasurable N (by
        filter_upwards [ae_mem_Ioo_gaussMeasure] with x _
        rw [Real.norm_eq_abs]; exact hhb _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
    have hint_ghT : Integrable (fun x => g x * h (gaussMap x)) gaussMeasure :=
      Integrable.of_bound (hg.mul (hh.comp measurable_gaussMap)).aestronglyMeasurable (M * N) (by
        filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hgb x (Ioo_subset_Icc_self hx))
          (hhb _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) (abs_nonneg _) hM)
    have h1 : ∫ x, transferOp (fun y => g y + M) x * (h x + N) ∂gaussMeasure =
        ∫ x, (transferOp g x * h x + transferOp g x * N + M * h x + M * N) ∂gaussMeasure :=
      integral_congr_ae (by
        filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
        rw [hg_add x (Ioo_subset_Icc_self hx)]; ring)
    have h2 : ∫ x, transferOp (fun y => g y + M) x * N ∂gaussMeasure =
        ∫ x, (transferOp g x * N + M * N) ∂gaussMeasure :=
      integral_congr_ae (by
        filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
        rw [hg_add x (Ioo_subset_Icc_self hx)]; ring)
    have h3 : ∫ x, transferOp (fun _ => M) x * (h x + N) ∂gaussMeasure =
        ∫ x, (M * h x + M * N) ∂gaussMeasure :=
      integral_congr_ae (by
        filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
        have : transferOp (fun _ => M) x = M := by
          simp only [transferOp, tsum_mul_right, (hasSum_cylWeight_singleton hx.1.le).tsum_eq, one_mul]
        rw [this]; ring)
    have hi1 : ∫ x, (transferOp g x * h x + transferOp g x * N + M * h x + M * N) ∂gaussMeasure =
        (∫ x, transferOp g x * h x ∂gaussMeasure) + (∫ x, transferOp g x * N ∂gaussMeasure) +
        (∫ x, M * h x ∂gaussMeasure) + M * N := by
      have hPN : Integrable (fun x => transferOp g x * N) gaussMeasure := hint_P.mul_const N
      have hMh : Integrable (fun x => M * h x) gaussMeasure := hint_h.const_mul M
      have hMN : Integrable (fun _ : ℝ => M * N) gaussMeasure := integrable_const _
      rw [integral_add (f := fun x => transferOp g x * h x + transferOp g x * N + M * h x)
            (g := fun _ => M * N) ((hint_Ph.add hPN).add hMh) hMN,
        integral_add (f := fun x => transferOp g x * h x + transferOp g x * N)
            (g := fun x => M * h x) (hint_Ph.add hPN) hMh,
        integral_add (f := fun x => transferOp g x * h x) (g := fun x => transferOp g x * N)
            hint_Ph hPN,
        integral_const]; simp
    have hi2 : ∫ x, (g x + M) * (h (gaussMap x) + N) ∂gaussMeasure =
        (∫ x, g x * h (gaussMap x) ∂gaussMeasure) + (∫ x, g x * N ∂gaussMeasure) +
        (∫ x, M * h (gaussMap x) ∂gaussMeasure) + M * N := by
      have hgN : Integrable (fun x => g x * N) gaussMeasure := hint_g.mul_const N
      have hMhT : Integrable (fun x => M * h (gaussMap x)) gaussMeasure := hint_hT.const_mul M
      have hMN : Integrable (fun _ : ℝ => M * N) gaussMeasure := integrable_const _
      have hfun : (fun x => (g x + M) * (h (gaussMap x) + N)) =
          fun x => g x * h (gaussMap x) + g x * N + M * h (gaussMap x) + M * N := funext fun _ => by ring
      rw [hfun,
        integral_add (f := fun x => g x * h (gaussMap x) + g x * N + M * h (gaussMap x))
            (g := fun _ => M * N) ((hint_ghT.add hgN).add hMhT) hMN,
        integral_add (f := fun x => g x * h (gaussMap x) + g x * N)
            (g := fun x => M * h (gaussMap x)) (hint_ghT.add hgN) hMhT,
        integral_add (f := fun x => g x * h (gaussMap x)) (g := fun x => g x * N)
            hint_ghT hgN,
        integral_const]; simp
    have hi3 : ∫ x, (transferOp g x * N + M * N) ∂gaussMeasure =
        (∫ x, transferOp g x * N ∂gaussMeasure) + M * N := by
      rw [integral_add (f := fun x => transferOp g x * N) (g := fun _ => M * N)
            (hint_P.mul_const N) (integrable_const _), integral_const]; simp
    have hi4 : ∫ x, (g x + M) * N ∂gaussMeasure = (∫ x, g x * N ∂gaussMeasure) + M * N := by
      have hfun : (fun x => (g x + M) * N) = fun x => g x * N + M * N := funext fun _ => by ring
      rw [hfun, integral_add (f := fun x => g x * N) (g := fun _ => M * N)
            (hint_g.mul_const N) (integrable_const _), integral_const]; simp
    have hi5 : ∫ x, (M * h x + M * N) ∂gaussMeasure = (∫ x, M * h x ∂gaussMeasure) + M * N := by
      rw [integral_add (f := fun x => M * h x) (g := fun _ => M * N)
            (hint_h.const_mul M) (integrable_const _), integral_const]; simp
    have hi6 : ∫ x, M * (h (gaussMap x) + N) ∂gaussMeasure =
        (∫ x, M * h (gaussMap x) ∂gaussMeasure) + M * N := by
      have hfun : (fun x => M * (h (gaussMap x) + N)) = fun x => M * h (gaussMap x) + M * N := funext fun _ => by ring
      rw [hfun, integral_add (f := fun x => M * h (gaussMap x)) (g := fun _ => M * N)
            (hint_hT.const_mul M) (integrable_const _), integral_const]; simp
    linarith [hd_MN, hd_M, hd_N, h1, h2, h3, hi1, hi2, hi3, hi4, hi5, hi6]
  let rec transferOp_iter_duality {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
      {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
      (hgb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N) :
      ∀ m : ℕ, ∫ x, transferOp^[m] g x * h x ∂gaussMeasure =
        ∫ x, g x * h (gaussMap^[m] x) ∂gaussMeasure
    | 0 => by simp
    | m + 1 => by
        have hPm_meas := measurable_transferOp_iter hg m
        have hPm_bd := transferOp_iter_abs_le hM hgb m
        rw [Function.iterate_succ_apply',
          transferOp_duality_real hPm_meas hh hM hN hPm_bd hhb]
        have hhT_bd : ∀ x ∈ Icc (0 : ℝ) 1, |h (gaussMap x)| ≤ N := fun x _ =>
          hhb _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
        have hrec := transferOp_iter_duality hg (hh.comp measurable_gaussMap) hM hN hgb hhT_bd m
        have hcomm : ∀ x : ℝ, gaussMap (gaussMap^[m] x) = gaussMap^[m] (gaussMap x) := fun x => by
          rw [← Function.iterate_succ_apply' gaussMap m x, Function.iterate_succ_apply gaussMap m x]
        simp only [Function.comp_apply, hcomm] at hrec
        simpa only [Function.iterate_succ_apply] using hrec
  have renormP2_mem_cone {g : ℝ → ℝ} (hg : InCone2 g) : InCone2 (renormP2 g) := by
    have hgb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ Real.exp 2 := fun x hx => by
      rw [abs_of_pos (hg.1 x hx)]; exact (InCone2_bounds hg hx).2
    have h32 : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        transferOp (transferOp g) x ≤ Real.exp ((3 / 2 : ℝ) * |x - y|) * transferOp (transferOp g) y := by
      intro x hx y hy
      rw [transferOp_two_eq (Real.exp_pos 2).le hgb hx,
        transferOp_two_eq (Real.exp_pos 2).le hgb hy]
      have hsum_w : ∀ z ∈ Icc (0 : ℝ) 1,
          Summable (fun p : ℕ × ℕ => cylWeight [p.1 + 1, p.2 + 1] z * g (cylMap [p.1 + 1, p.2 + 1] z)) := by
        intro z hz
        have hmap_nn : ∀ d2 : ℕ, 0 ≤ cylMap [d2 + 1] z := fun d2 => by
          rw [cylMap_singleton]
          have hd1 : (1 : ℝ) ≤ (d2 + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d2
          exact one_div_nonneg.mpr (by linarith [hz.1])
        let F : ℕ × ℕ → ℝ := fun p => cylWeight [p.1 + 1] z * cylWeight [p.2 + 1] (cylMap [p.1 + 1] z)
        have hF_s : Summable F := (summable_prod_of_nonneg fun p =>
          mul_nonneg (cylWeight_pos (w := [p.1 + 1]) (by simp) hz.1).le (cylWeight_pos (w := [p.2 + 1]) (by simp) (hmap_nn p.1)).le).mpr
          ⟨fun d => by dsimp only [F]; exact (hasSum_cylWeight_singleton (hmap_nn d)).summable.mul_left _,
           by
             have heq : (fun d : ℕ => ∑' k : ℕ, F (d, k)) = fun d : ℕ => cylWeight [d + 1] z := by
               funext d; change ∑' k : ℕ, cylWeight [d + 1] z * cylWeight [k + 1] (cylMap [d + 1] z) = _
               rw [tsum_mul_left, (hasSum_cylWeight_singleton (hmap_nn d)).tsum_eq, mul_one]
             rw [heq]; exact (hasSum_cylWeight_singleton hz.1).summable⟩
        have hsw : Summable (fun p : ℕ × ℕ => cylWeight [p.1 + 1, p.2 + 1] z) := by
          have hcomp := hF_s.comp_injective Prod.swap_injective
          refine hcomp.congr fun p => ?_
          have h := cylWeight_append (w₁ := [p.1 + 1]) (w₂ := [p.2 + 1]) (by simp) (by simp) hz.1
          dsimp only [Function.comp_apply, Prod.swap, F]; simp only [List.singleton_append] at h
          rw [h]; ring
        refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ => cylWeight [p.1 + 1, p.2 + 1] z * Real.exp 2)
          (hsw.mul_right _) fun p => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cylWeight_pos (w := [p.1 + 1, p.2 + 1]) (by simp) hz.1)]
        have hm : cylMap [p.1 + 1, p.2 + 1] z ∈ Icc (0 : ℝ) 1 := by
          rw [cylMap_cons (d := p.1 + 1) (w := [p.2 + 1]) (Nat.succ_pos _) (by simp) hz.1, cylMap_singleton]
          have hd1 : (1 : ℝ) ≤ (p.1 + 1 : ℕ) := by exact_mod_cast Nat.succ_pos _
          have hden : 0 < ((p.1 + 1 : ℕ) : ℝ) + cylMap [p.2 + 1] z := by linarith [hmap_nn p.2]
          exact ⟨one_div_nonneg.mpr hden.le, (div_le_one hden).mpr (by linarith [hmap_nn p.2])⟩
        exact mul_le_mul_of_nonneg_left (hgb _ hm) (cylWeight_pos (w := [p.1 + 1, p.2 + 1]) (by simp) hz.1).le
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun p => ?_) (hsum_w x hx) ((hsum_w y hy).mul_left _)
      have hw_bd := cylWeight_log_lip (w := [p.1 + 1, p.2 + 1]) (by simp) hx hy
      have hmap_mem : ∀ z ∈ Icc (0 : ℝ) 1, cylMap [p.1 + 1, p.2 + 1] z ∈ Icc (0 : ℝ) 1 := fun z hz => by
        rw [cylMap_cons (d := p.1 + 1) (w := [p.2 + 1]) (Nat.succ_pos _) (by simp) hz.1, cylMap_singleton]
        have hmnn : 0 ≤ cylMap [p.2 + 1] z := by
          rw [cylMap_singleton]; have : (1 : ℝ) ≤ (p.2 + 1 : ℕ) := by exact_mod_cast Nat.succ_pos _
          exact one_div_nonneg.mpr (by linarith [hz.1])
        have hd1 : (1 : ℝ) ≤ (p.1 + 1 : ℕ) := by exact_mod_cast Nat.succ_pos _
        have hden : 0 < ((p.1 + 1 : ℕ) : ℝ) + cylMap [p.2 + 1] z := by linarith
        exact ⟨one_div_nonneg.mpr hden.le, (div_le_one hden).mpr (by linarith)⟩
      have hl_bd := cylMap_lip_quarter (w := [p.1 + 1, p.2 + 1]) (by simp) (by simp) hx.1 hy.1
      have hg_bd := hg.2.2.2 _ (hmap_mem x hx) _ (hmap_mem y hy)
      have hg_bd2 : g (cylMap [p.1 + 1, p.2 + 1] x) ≤
          Real.exp ((1 / 2 : ℝ) * |x - y|) * g (cylMap [p.1 + 1, p.2 + 1] y) :=
        hg_bd.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
          (hg.1 _ (hmap_mem y hy)).le)
      calc cylWeight [p.1 + 1, p.2 + 1] x * g (cylMap [p.1 + 1, p.2 + 1] x)
          ≤ (Real.exp |x - y| * cylWeight [p.1 + 1, p.2 + 1] y) *
              (Real.exp ((1 / 2 : ℝ) * |x - y|) * g (cylMap [p.1 + 1, p.2 + 1] y)) :=
            mul_le_mul hw_bd hg_bd2 (hg.1 _ (hmap_mem x hx)).le
              (mul_nonneg (Real.exp_pos _).le (cylWeight_pos (w := [p.1 + 1, p.2 + 1]) (by simp) hy.1).le)
        _ = Real.exp ((3 / 2 : ℝ) * |x - y|) *
              (cylWeight [p.1 + 1, p.2 + 1] y * g (cylMap [p.1 + 1, p.2 + 1] y)) := by
            rw [show (3 / 2 : ℝ) * |x - y| = |x - y| + (1 / 2 : ℝ) * |x - y| by ring, Real.exp_add]
            ring
    have hP2_int : ∫ x, transferOp (transferOp g) x ∂gaussMeasure = 1 := by
      have h1 := transferOp_iter_duality (h := fun _ => (1 : ℝ)) hg.2.1 measurable_const
        (Real.exp_pos 2).le zero_le_one hgb (fun _ _ => by norm_num) 2
      simpa [hg.2.2.1] using h1
    have hP2_ge : ∀ x ∈ Icc (0 : ℝ) 1, Real.exp (-3 / 2) ≤ transferOp (transferOp g) x := by
      intro x hx
      have hP2_bd : ∀ y ∈ Icc (0 : ℝ) 1, transferOp (transferOp g) y ≤
          Real.exp (3 / 2) * transferOp (transferOp g) x := fun y hy => by
        have hd : |y - x| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1, hx.2], by linarith [hy.2, hx.1]⟩
        have hpos : 0 ≤ transferOp (transferOp g) x := by
          rw [transferOp_two_eq (Real.exp_pos 2).le hgb hx]
          refine tsum_nonneg fun p => mul_nonneg (cylWeight_pos (w := [p.1 + 1, p.2 + 1]) (by simp) hx.1).le ?_
          have hm : cylMap [p.1 + 1, p.2 + 1] x ∈ Icc (0 : ℝ) 1 := by
            rw [cylMap_cons (d := p.1 + 1) (w := [p.2 + 1]) (Nat.succ_pos _) (by simp) hx.1, cylMap_singleton]
            have hmnn : 0 ≤ cylMap [p.2 + 1] x := by
              rw [cylMap_singleton]; have : (1 : ℝ) ≤ (p.2 + 1 : ℕ) := by exact_mod_cast Nat.succ_pos _
              exact one_div_nonneg.mpr (by linarith [hx.1])
            have hd1 : (1 : ℝ) ≤ (p.1 + 1 : ℕ) := by exact_mod_cast Nat.succ_pos _
            exact ⟨one_div_nonneg.mpr (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
          exact (hg.1 _ hm).le
        exact (h32 y hy x hx).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hpos)
      have hint_P2 : Integrable (transferOp (transferOp g)) gaussMeasure := by
        refine Integrable.of_bound (measurable_transferOp (measurable_transferOp hg.2.1)).aestronglyMeasurable
          (Real.exp (3 / 2) * transferOp (transferOp g) x) ?_
        filter_upwards [ae_mem_Ioo_gaussMeasure] with y hy
        have hnn : 0 ≤ transferOp (transferOp g) y :=
          transferOp_nonneg (fun z hz => transferOp_nonneg (fun u hu => (hg.1 u (Ioo_subset_Icc_self hu)).le) hz) hy
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact hP2_bd y (Ioo_subset_Icc_self hy)
      have h1 : 1 ≤ Real.exp (3 / 2) * transferOp (transferOp g) x := by
        rw [← hP2_int]
        calc ∫ y, transferOp (transferOp g) y ∂gaussMeasure
            ≤ ∫ _, Real.exp (3 / 2) * transferOp (transferOp g) x ∂gaussMeasure :=
              integral_mono_ae hint_P2 (integrable_const _) (by
                filter_upwards [ae_mem_Ioo_gaussMeasure] with y hy
                exact hP2_bd y (Ioo_subset_Icc_self hy))
          _ = Real.exp (3 / 2) * transferOp (transferOp g) x := by simp
      calc Real.exp (-3 / 2) = Real.exp (-3 / 2) * 1 := (mul_one _).symm
        _ ≤ Real.exp (-3 / 2) * (Real.exp (3 / 2) * transferOp (transferOp g) x) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = (Real.exp (-3 / 2) * Real.exp (3 / 2)) * transferOp (transferOp g) x := (mul_assoc _ _ _).symm
        _ = transferOp (transferOp g) x := by rw [← Real.exp_add]; norm_num
    have h1d : 0 < 1 - gaussDelta := by linarith [gaussDelta_lt_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [renormP2]
      exact div_pos (by have := hP2_ge x hx; simp only [gaussDelta]; linarith [Real.exp_pos (-3 / 2 : ℝ)]) h1d
    · exact ((measurable_transferOp (measurable_transferOp hg.2.1)).sub measurable_const).div_const _
    · simp only [renormP2]
      rw [integral_div]
      have hint_P2 : Integrable (transferOp (transferOp g)) gaussMeasure := by
        refine Integrable.of_bound (measurable_transferOp (measurable_transferOp hg.2.1)).aestronglyMeasurable
          (Real.exp 2) ?_
        filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
        have hxc := Ioo_subset_Icc_self hx
        have hP2b : |transferOp (transferOp g) x| ≤ Real.exp 2 :=
          transferOp_abs_le (Real.exp_pos 2).le (fun z hz => transferOp_abs_le (Real.exp_pos 2).le hgb hz) hxc
        rw [Real.norm_eq_abs]; exact hP2b
      rw [integral_sub hint_P2 (integrable_const _), hP2_int, integral_const]; simp [h1d.ne']
    · intro x hx y hy
      simp only [renormP2]
      rw [div_le_iff₀ h1d, mul_div_assoc', div_mul_cancel₀ _ h1d.ne']
      have hpy_ge : Real.exp (-3 / 2) ≤ transferOp (transferOp g) y := hP2_ge y hy
      have hδ_le : gaussDelta ≤ (1 / 4 : ℝ) * transferOp (transferOp g) y := by
        simp only [gaussDelta]; linarith
      have hstep := h32 x hx y hy
      have hexp := doeblin_exp_ineq (abs_nonneg (x - y))
      have hnn_exp : 0 ≤ Real.exp ((3 / 2 : ℝ) * |x - y|) - 1 := by
        linarith [Real.one_le_exp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (abs_nonneg (x - y)))]
      have hP_le : transferOp (transferOp g) y ≤ (4 / 3 : ℝ) * (transferOp (transferOp g) y - gaussDelta) := by
        linarith
      have h1 := mul_le_mul_of_nonneg_left hP_le hnn_exp
      have h2 := mul_le_mul_of_nonneg_right hexp (by linarith [gaussDelta_pos] : 0 ≤ transferOp (transferOp g) y - gaussDelta)
      linarith
  let rec transferOp_two_pow_decay {g : ℝ → ℝ} (hg : InCone2 g) :
      ∀ k : ℕ, ∀ x ∈ Icc (0 : ℝ) 1,
        |transferOp^[2 * k] g x - 1| ≤ (1 - gaussDelta) ^ k * (Real.exp 2 - 1)
    | 0, x, hx => by
        simp only [mul_zero, Function.iterate_zero_apply, pow_zero, one_mul]
        have ⟨hlo, hhi⟩ := InCone2_bounds hg hx
        have he : Real.exp (-2) ≥ 1 - (Real.exp 2 - 1) := by
          have h1 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
          have h2 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
          nlinarith [sq_nonneg (Real.exp 2 - 1), Real.exp_pos (-2 : ℝ)]
        rw [abs_le]; constructor <;> linarith
    | k + 1, x, hx => by
        have hrew : ∀ (f : ℝ → ℝ) (z : ℝ), z ∈ Icc (0 : ℝ) 1 →
            transferOp (transferOp f) z - 1 = (1 - gaussDelta) * (renormP2 f z - 1) := fun f z _ => by
          have h1d : 1 - gaussDelta ≠ 0 := by linarith [gaussDelta_lt_one]
          simp only [renormP2]; field_simp [h1d]; ring
        have hstep_eq : ∀ z ∈ Icc (0 : ℝ) 1,
            transferOp^[2 * (k + 1)] g z - 1 =
              (1 - gaussDelta) * (transferOp^[2 * k] (renormP2 g) z - 1) := by
          intro z hz
          rw [show 2 * (k + 1) = 2 * k + 2 by ring, Function.iterate_add_apply]
          have haff : ∀ (m : ℕ) (f : ℝ → ℝ) {M : ℝ}, 0 ≤ M → (∀ u ∈ Icc (0 : ℝ) 1, |f u| ≤ M) →
              ∀ u ∈ Icc (0 : ℝ) 1,
                transferOp^[m] (fun v => (f v - gaussDelta) / (1 - gaussDelta)) u =
                  (transferOp^[m] f u - gaussDelta) / (1 - gaussDelta) := by
            intro m f M hM hf
            induction m with
            | zero => intro u _; rfl
            | succ m ih =>
                intro u hu
                have h1d : 0 < 1 - gaussDelta := by linarith [gaussDelta_lt_one]
                have hfm_bd := transferOp_iter_abs_le hM hf m
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                have hcongr : transferOp (transferOp^[m] (fun v => (f v - gaussDelta) / (1 - gaussDelta))) u =
                    transferOp (fun v => (transferOp^[m] f v - gaussDelta) / (1 - gaussDelta)) u := by
                  simp only [transferOp]
                  refine tsum_congr fun d => ?_
                  have hm : cylMap [d + 1] u ∈ Icc (0 : ℝ) 1 := by
                    rw [cylMap_singleton]
                    have hd1 : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
                    exact ⟨one_div_nonneg.mpr (by linarith [hu.1]),
                      (div_le_one (by linarith [hu.1])).mpr (by linarith [hu.1])⟩
                  rw [ih _ hm]
                rw [hcongr]
                simp only [transferOp]
                have hs1 := transferOp_summable_of_bounded hM hfm_bd hu
                have hs2 := (hasSum_cylWeight_singleton hu.1).summable.mul_right gaussDelta
                have hrew2 : (fun d : ℕ => cylWeight [d + 1] u * ((transferOp^[m] f (cylMap [d + 1] u) - gaussDelta) / (1 - gaussDelta))) =
                    fun d : ℕ => (1 - gaussDelta)⁻¹ * (cylWeight [d + 1] u * transferOp^[m] f (cylMap [d + 1] u) -
                      cylWeight [d + 1] u * gaussDelta) := funext fun _ => by ring
                rw [hrew2, tsum_mul_left, hs1.tsum_sub hs2, tsum_mul_right,
                  (hasSum_cylWeight_singleton hu.1).tsum_eq, one_mul]
                ring
          have hP2_bd : ∀ u ∈ Icc (0 : ℝ) 1, |transferOp^[2] g u| ≤ Real.exp 2 := by
            intro u hu
            have hgb : ∀ v ∈ Icc (0 : ℝ) 1, |g v| ≤ Real.exp 2 := fun v hv => by
              rw [abs_of_pos (hg.1 v hv)]; exact (InCone2_bounds hg hv).2
            have hs1 : ∀ v ∈ Icc (0 : ℝ) 1, |transferOp g v| ≤ Real.exp 2 := fun v hv => by
              have hs := transferOp_summable_of_bounded (Real.exp_pos 2).le hgb hv
              dsimp only [transferOp]
              calc |∑' d : ℕ, cylWeight [d + 1] v * g (cylMap [d + 1] v)|
                  ≤ ∑' d : ℕ, |cylWeight [d + 1] v * g (cylMap [d + 1] v)| :=
                    norm_tsum_le_tsum_norm hs.norm
                _ ≤ ∑' d : ℕ, cylWeight [d + 1] v * Real.exp 2 :=
                    Summable.tsum_le_tsum (fun d => by
                      rw [abs_mul, abs_of_pos (cylWeight_pos (w := [d + 1]) (by simp) hv.1)]
                      have hd1 : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
                      exact mul_le_mul_of_nonneg_left (hgb _ (by
                        rw [cylMap_singleton]
                        exact ⟨one_div_nonneg.mpr (by linarith [hv.1]),
                          (div_le_one (by linarith [hv.1])).mpr (by linarith [hv.1])⟩))
                        (cylWeight_pos (w := [d + 1]) (by simp) hv.1).le) hs.norm
                      ((hasSum_cylWeight_singleton hv.1).summable.mul_right _)
                _ = Real.exp 2 := by rw [tsum_mul_right, (hasSum_cylWeight_singleton hv.1).tsum_eq, one_mul]
            have hs2 := transferOp_summable_of_bounded (Real.exp_pos 2).le hs1 hu
            change |transferOp (transferOp g) u| ≤ Real.exp 2
            dsimp only [transferOp]
            calc |∑' d : ℕ, cylWeight [d + 1] u * transferOp g (cylMap [d + 1] u)|
                ≤ ∑' d : ℕ, |cylWeight [d + 1] u * transferOp g (cylMap [d + 1] u)| :=
                  norm_tsum_le_tsum_norm hs2.norm
              _ ≤ ∑' d : ℕ, cylWeight [d + 1] u * Real.exp 2 :=
                  Summable.tsum_le_tsum (fun d => by
                    rw [abs_mul, abs_of_pos (cylWeight_pos (w := [d + 1]) (by simp) hu.1)]
                    have hd1 : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
                    exact mul_le_mul_of_nonneg_left (hs1 _ (by
                      rw [cylMap_singleton]
                      exact ⟨one_div_nonneg.mpr (by linarith [hu.1]),
                        (div_le_one (by linarith [hu.1])).mpr (by linarith [hu.1])⟩))
                      (cylWeight_pos (w := [d + 1]) (by simp) hu.1).le) hs2.norm
                    ((hasSum_cylWeight_singleton hu.1).summable.mul_right _)
              _ = Real.exp 2 := by rw [tsum_mul_right, (hasSum_cylWeight_singleton hu.1).tsum_eq, one_mul]
          have h := haff (2 * k) (transferOp^[2] g) (Real.exp_pos 2).le hP2_bd z hz
          rw [show renormP2 g = fun v => (transferOp^[2] g v - gaussDelta) / (1 - gaussDelta) from rfl, h]
          rw [← Function.iterate_add_apply, show 2 * k + 2 = 2 * k + 2 from rfl]
          have h1d : 1 - gaussDelta ≠ 0 := by linarith [gaussDelta_lt_one]
          field_simp [h1d]; ring
        rw [hstep_eq x hx, abs_mul, abs_of_pos (by linarith [gaussDelta_lt_one])]
        have ih := transferOp_two_pow_decay (renormP2_mem_cone hg) k x hx
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left ih (by linarith [gaussDelta_lt_one])).trans_eq (by ring)
  have gaussMixRho_pos : 0 < gaussMixRho :=
    Real.sqrt_pos.mpr (by linarith [gaussDelta_lt_one])
  have gaussMixRho_lt_one : gaussMixRho < 1 := by
    dsimp only [gaussMixRho]; rw [Real.sqrt_lt' (by norm_num)]; linarith [gaussDelta_pos]
  have gaussMixC_pos : 0 < gaussMixC :=
    div_pos (by linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)]) gaussMixRho_pos
  have transferOp_iter_decay {g : ℝ → ℝ} (hg : InCone2 g) (m : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      |transferOp^[m] g x - 1| ≤ gaussMixC * gaussMixRho ^ m := by
    have h1d : 0 < 1 - gaussDelta := by linarith [gaussDelta_lt_one]
    have hsq : gaussMixRho ^ 2 = 1 - gaussDelta := Real.sq_sqrt h1d.le
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h := transferOp_two_pow_decay hg k x hx
      rw [show k + k = 2 * k by ring]
      rw [show gaussMixRho ^ (2 * k) = (gaussMixRho ^ 2) ^ k by rw [pow_mul], hsq]
      have hCge : Real.exp 2 - 1 ≤ gaussMixC := by
        simp only [gaussMixC]
        exact le_div_self (by linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)])
          gaussMixRho_pos gaussMixRho_lt_one.le
      exact h.trans (mul_le_mul_of_nonneg_left hCge (pow_nonneg h1d.le k) |>.trans_eq (mul_comm _ _))
    · have hbd : ∀ z ∈ Icc (0 : ℝ) 1, |transferOp^[2 * k] g z - 1| ≤ (1 - gaussDelta) ^ k * (Real.exp 2 - 1) :=
        fun z hz => transferOp_two_pow_decay hg k z hz
      have hsum := transferOp_summable_of_bounded (mul_nonneg (pow_nonneg h1d.le k)
        (by linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)])) hbd hx
      rw [show 2 * k + 1 = (2 * k).succ from rfl, Function.iterate_succ_apply']
      have hsub : transferOp (transferOp^[2 * k] g) x - 1 =
          ∑' d : ℕ, cylWeight [d + 1] x * (transferOp^[2 * k] g (cylMap [d + 1] x) - 1) := by
        have h1 := (hasSum_cylWeight_singleton hx.1).summable
        have hs_f : Summable (fun d : ℕ => cylWeight [d + 1] x * transferOp^[2 * k] g (cylMap [d + 1] x)) := by
          have : (fun d : ℕ => cylWeight [d + 1] x * transferOp^[2 * k] g (cylMap [d + 1] x)) =
              fun d : ℕ => cylWeight [d + 1] x * (transferOp^[2 * k] g (cylMap [d + 1] x) - 1) +
                cylWeight [d + 1] x := funext fun _ => by ring
          rw [this]; exact hsum.add h1
        rw [show (fun d : ℕ => cylWeight [d + 1] x * (transferOp^[2 * k] g (cylMap [d + 1] x) - 1)) =
            fun d : ℕ => cylWeight [d + 1] x * transferOp^[2 * k] g (cylMap [d + 1] x) -
              cylWeight [d + 1] x from funext fun _ => by ring,
          hs_f.tsum_sub h1, (hasSum_cylWeight_singleton hx.1).tsum_eq]
      rw [hsub]
      calc |∑' d : ℕ, cylWeight [d + 1] x * (transferOp^[2 * k] g (cylMap [d + 1] x) - 1)|
          ≤ ∑' d : ℕ, |cylWeight [d + 1] x * (transferOp^[2 * k] g (cylMap [d + 1] x) - 1)| :=
            norm_tsum_le_tsum_norm hsum.norm
        _ ≤ ∑' d : ℕ, cylWeight [d + 1] x * ((1 - gaussDelta) ^ k * (Real.exp 2 - 1)) :=
            Summable.tsum_le_tsum (fun d => by
              rw [abs_mul, abs_of_pos (cylWeight_pos (w := [d + 1]) (by simp) hx.1)]
              have hd1 : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
              exact mul_le_mul_of_nonneg_left (hbd _ (by
                rw [cylMap_singleton]
                exact ⟨one_div_nonneg.mpr (by linarith [hx.1]),
                  (div_le_one (by linarith [hx.1])).mpr (by linarith [hx.1])⟩))
                (cylWeight_pos (w := [d + 1]) (by simp) hx.1).le) hsum.norm
              ((hasSum_cylWeight_singleton hx.1).summable.mul_right _)
        _ = (1 - gaussDelta) ^ k * (Real.exp 2 - 1) := by
            rw [tsum_mul_right, (hasSum_cylWeight_singleton hx.1).tsum_eq, one_mul]
        _ = gaussMixC * gaussMixRho ^ (2 * k + 1) := by
            rw [pow_succ, pow_mul, hsq]; simp only [gaussMixC]
            field_simp [gaussMixRho_pos.ne']
  let rec psi_mixing_cone {g : ℝ → ℝ} (hg : InCone2 g) (m : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
      |∫ x, g x * B.indicator (fun _ => (1 : ℝ)) (gaussMap^[m] x) ∂gaussMeasure -
          (gaussMeasure B).toReal| ≤
        gaussMixC * gaussMixRho ^ m * (gaussMeasure B).toReal := by
    have hgb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ Real.exp 2 := fun x hx => by
      rw [abs_of_pos (hg.1 x hx)]; exact (InCone2_bounds hg hx).2
    have hBb : ∀ x ∈ Icc (0 : ℝ) 1, |B.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := fun x _ => by
      by_cases h : x ∈ B <;> simp [h]
    rw [← transferOp_iter_duality hg.2.1 (measurable_const.indicator hB) (Real.exp_pos 2).le
      zero_le_one hgb hBb m]
    have hνB : (gaussMeasure B).toReal = ∫ x, B.indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure := by
      have h := integral_indicator_one (μ := gaussMeasure) hB
      simpa only [Pi.one_def, measureReal_def] using h.symm
    rw [hνB, show (∫ x, transferOp^[m] g x * B.indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure) -
        ∫ x, B.indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure =
        ∫ x, (transferOp^[m] g x - 1) * B.indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure by
      rw [← integral_sub]
      · refine integral_congr_ae (Eventually.of_forall fun _ => by ring)
      · refine Integrable.of_bound
          ((measurable_transferOp_iter hg.2.1 m).mul (measurable_const.indicator hB)).aestronglyMeasurable
          (Real.exp 2) ?_
        filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
        have hxc := Ioo_subset_Icc_self hx
        have hPm_bd := transferOp_iter_abs_le (Real.exp_pos 2).le hgb m x hxc
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hBb x hxc)).trans hPm_bd
      · exact (integrable_const (1 : ℝ)).indicator hB]
    calc |∫ x, (transferOp^[m] g x - 1) * B.indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure|
        ≤ ∫ x, |(transferOp^[m] g x - 1) * B.indicator (fun _ => (1 : ℝ)) x| ∂gaussMeasure :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, (gaussMixC * gaussMixRho ^ m) * B.indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure := by
          refine integral_mono_ae ?_ (((integrable_const (1 : ℝ)).indicator hB).const_mul _) ?_
          · exact Integrable.of_bound
              (((measurable_transferOp_iter hg.2.1 m).sub measurable_const).mul
                (measurable_const.indicator hB)).abs.aestronglyMeasurable
              (gaussMixC * gaussMixRho ^ m) (by
              filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
              have hxc := Ioo_subset_Icc_self hx
              rw [Real.norm_eq_abs, abs_abs, abs_mul]
              exact (mul_le_of_le_one_right (abs_nonneg _) (hBb x hxc)).trans
                (transferOp_iter_decay hg m hxc))
          · filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
            by_cases h : x ∈ B
            · simp only [Set.indicator_of_mem h, mul_one]
              exact transferOp_iter_decay hg m (Ioo_subset_Icc_self hx)
            · simp [h]
      _ = gaussMixC * gaussMixRho ^ m * ∫ x, B.indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure :=
          integral_const_mul _ _
  have osc_mobius_ibp {a b q₁ q₀ C D M L : ℝ} (hab : a ≤ b) (hb1 : b ≤ 1)
      (ha0 : 0 ≤ a) (hq₁ : 0 < q₁) (hq₀ : 0 ≤ q₀) (hqle : q₀ ≤ q₁)
      (hΔ : D * q₁ - C * q₀ ≠ 0) {g g' : ℝ → ℝ}
      (hg : ∀ y ∈ Icc a b, HasDerivAt g (g' y) y)
      (hg'_cont : ContinuousOn g' (Icc a b))
      (hM : ∀ y ∈ Icc a b, |g y| ≤ M) (hL : ∀ y ∈ Icc a b, |g' y| ≤ L) :
      ‖∫ y in a..b, (g y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((C + D * y) / (q₁ + q₀ * y)))‖ ≤
        (12 * M + 4 * L) * q₁ ^ 2 / (2 * Real.pi * |D * q₁ - C * q₀|) := by
    have hba : b - a ≤ 1 := by linarith
    set Δc : ℂ := 2 * Real.pi * Complex.I * ((D * q₁ - C * q₀ : ℝ) : ℂ)
    have hΔc_ne : Δc ≠ 0 := by
      simp only [Δc]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero) (by exact_mod_cast hΔ)
    have hΔc_norm : ‖Δc‖ = 2 * Real.pi * |D * q₁ - C * q₀| := by
      simp only [Δc, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    let Φ : ℝ → ℝ := fun y => (C + D * y) / (q₁ + q₀ * y)
    let E : ℝ → ℂ := fun y => Complex.exp (2 * Real.pi * Complex.I * (Φ y : ℂ))
    let F : ℝ → ℂ := fun y => ((g y * (q₁ + q₀ * y) ^ 2 : ℝ) : ℂ) / Δc * E y
    let R : ℝ → ℂ := fun y =>
      (((g' y * (q₁ + q₀ * y) ^ 2 + 2 * q₀ * (q₁ + q₀ * y) * g y : ℝ) : ℂ) / Δc) * E y
    have hE_norm : ∀ y : ℝ, ‖E y‖ = 1 := fun y => by
      simp only [E, Complex.norm_exp]
      have : (2 * ↑Real.pi * Complex.I * ↑(Φ y) : ℂ).re = 0 := by simp
      rw [this, Real.exp_zero]
    have hden_pos : ∀ y ∈ Icc a b, 0 < q₁ + q₀ * y := fun y hy => by nlinarith [hy.1]
    have hden_hi : ∀ y ∈ Icc a b, q₁ + q₀ * y ≤ 2 * q₁ := fun y hy => by nlinarith [hy.2]
    have hF_deriv : ∀ y ∈ Set.uIcc a b,
        HasDerivAt F ((g y : ℂ) * E y + R y) y := by
      intro y hy
      rw [Set.uIcc_of_le hab] at hy
      have hd_pos := hden_pos y hy
      have hd_ne : q₁ + q₀ * y ≠ 0 := hd_pos.ne'
      have hΦ_d : HasDerivAt Φ ((D * q₁ - C * q₀) / (q₁ + q₀ * y) ^ 2) y := by
        have hnum : HasDerivAt (fun t => C + D * t) D y := by
          simpa using ((hasDerivAt_id y).const_mul D).const_add C
        have hden : HasDerivAt (fun t => q₁ + q₀ * t) q₀ y := by
          simpa using ((hasDerivAt_id y).const_mul q₀).const_add q₁
        refine (hnum.div hden hd_ne).congr_deriv ?_
        field_simp [hd_ne]; ring
      have hE_d : HasDerivAt E ((Δc / ((q₁ + q₀ * y : ℂ) ^ 2)) * E y) y := by
        have hlin := (hΦ_d.ofReal_comp).const_mul (2 * (Real.pi : ℂ) * Complex.I)
        refine ((Complex.hasDerivAt_exp _).comp y hlin).congr_deriv ?_
        have hdc : (q₁ + q₀ * y : ℂ) ≠ 0 := by exact_mod_cast hd_ne
        change E y * (2 * ↑Real.pi * Complex.I * ↑((D * q₁ - C * q₀) / (q₁ + q₀ * y) ^ 2)) =
          (Δc / (↑q₁ + ↑q₀ * ↑y) ^ 2) * E y
        simp only [Δc]; push_cast
        have hdc2 : (↑q₁ + ↑q₀ * ↑y : ℂ) ≠ 0 := by exact_mod_cast hd_ne
        field_simp [hdc2]
      have hP_d : HasDerivAt (fun t => ((g t * (q₁ + q₀ * t) ^ 2 : ℝ) : ℂ))
          ((g' y * (q₁ + q₀ * y) ^ 2 + 2 * q₀ * (q₁ + q₀ * y) * g y : ℝ) : ℂ) y := by
        have hlin : HasDerivAt (fun t => q₁ + q₀ * t) q₀ y := by
          simpa using ((hasDerivAt_id y).const_mul q₀).const_add q₁
        have h1 : HasDerivAt (fun t => (q₁ + q₀ * t) ^ 2) (2 * (q₁ + q₀ * y) * q₀) y :=
          (hlin.pow 2).congr_deriv (by ring)
        exact (((hg y hy).mul h1).congr_deriv (by ring)).ofReal_comp
      refine ((hP_d.div_const Δc).mul hE_d).congr_deriv ?_
      have hdc2 : (↑q₁ + ↑q₀ * ↑y : ℂ) ≠ 0 := by exact_mod_cast hd_ne
      simp only [R]; push_cast
      field_simp [hΔc_ne, hdc2]
      ring
    have hg_cont : ContinuousOn g (Icc a b) := fun y hy => (hg y hy).continuousAt.continuousWithinAt
    have hE_cont : ContinuousOn E (Icc a b) := by
      have hΦ_cont : ContinuousOn Φ (Icc a b) :=
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).div
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          (fun y hy => (hden_pos y hy).ne')
      exact Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hΦ_cont))
    have hLHS_int : IntervalIntegrable (fun y => (g y : ℂ) * E y) volume a b := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hab]
      exact (Complex.continuous_ofReal.comp_continuousOn hg_cont).mul hE_cont
    have hR_int : IntervalIntegrable R volume a b := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hab]
      have hd_cont : ContinuousOn (fun y : ℝ => q₁ + q₀ * y) (Icc a b) :=
        continuousOn_const.add (continuousOn_const.mul continuousOn_id)
      have hnum_cont : ContinuousOn (fun y : ℝ => g' y * (q₁ + q₀ * y) ^ 2 + 2 * q₀ * (q₁ + q₀ * y) * g y) (Icc a b) :=
        (hg'_cont.mul (hd_cont.pow 2)).add ((continuousOn_const.mul hd_cont).mul hg_cont)
      exact ((Complex.continuous_ofReal.comp_continuousOn hnum_cont).div_const Δc).mul hE_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hLHS_int.add hR_int)
    rw [intervalIntegral.integral_add hLHS_int hR_int] at hftc
    have hmain_eq : ∫ y in a..b, (g y : ℂ) * E y = (F b - F a) - ∫ y in a..b, R y := by
      linear_combination hftc
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
    have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL a ⟨le_rfl, hab⟩)
    have hF_bd : ∀ y ∈ Icc a b, ‖F y‖ ≤ 4 * M * q₁ ^ 2 / ‖Δc‖ := fun y hy => by
      simp only [F, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, hE_norm, mul_one]
      rw [abs_of_pos (sq_pos_of_pos (hden_pos y hy))]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      have h1 : (q₁ + q₀ * y) ^ 2 ≤ 4 * q₁ ^ 2 := by nlinarith [hden_hi y hy, hden_pos y hy]
      calc |g y| * (q₁ + q₀ * y) ^ 2 ≤ M * (4 * q₁ ^ 2) :=
            mul_le_mul (hM y hy) h1 (sq_nonneg _) hM0
        _ = 4 * M * q₁ ^ 2 := by ring
    have hR_bd : ∀ y ∈ Ioc a b, ‖R y‖ ≤ (4 * L + 4 * M) * q₁ ^ 2 / ‖Δc‖ := fun y hy => by
      have hyc : y ∈ Icc a b := Ioc_subset_Icc_self hy
      simp only [R, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, hE_norm, mul_one]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      have hdp := hden_pos y hyc
      have hdh := hden_hi y hyc
      have hsq : (q₁ + q₀ * y) ^ 2 ≤ 4 * q₁ ^ 2 := by nlinarith
      calc |g' y * (q₁ + q₀ * y) ^ 2 + 2 * q₀ * (q₁ + q₀ * y) * g y|
          ≤ |g' y * (q₁ + q₀ * y) ^ 2| + |2 * q₀ * (q₁ + q₀ * y) * g y| := abs_add_le _ _
        _ = |g' y| * (q₁ + q₀ * y) ^ 2 + 2 * q₀ * (q₁ + q₀ * y) * |g y| := by
            rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hdp),
              abs_of_nonneg (by positivity : 0 ≤ 2 * q₀ * (q₁ + q₀ * y))]
        _ ≤ L * (4 * q₁ ^ 2) + 2 * q₁ * (2 * q₁) * M := by
            apply add_le_add
            · exact mul_le_mul (hL y hyc) hsq (sq_nonneg _) hL0
            · exact mul_le_mul (by nlinarith) (hM y hyc) (abs_nonneg _) (by positivity)
        _ = (4 * L + 4 * M) * q₁ ^ 2 := by ring
    have hgoal_eq : (fun y : ℝ => (g y : ℂ) * E y) =
        fun y : ℝ => (g y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((C + D * y) / (q₁ + q₀ * y))) := by
      funext y; simp only [E, Φ]; push_cast; rfl
    rw [← hgoal_eq, hmain_eq, ← hΔc_norm]
    calc ‖(F b - F a) - ∫ y in a..b, R y‖
        ≤ ‖F b‖ + ‖F a‖ + ‖∫ y in a..b, R y‖ := by
          have h1 := norm_sub_le (F b - F a) (∫ y in a..b, R y)
          have h2 := norm_sub_le (F b) (F a)
          linarith
      _ ≤ 4 * M * q₁ ^ 2 / ‖Δc‖ + 4 * M * q₁ ^ 2 / ‖Δc‖ +
            ((4 * L + 4 * M) * q₁ ^ 2 / ‖Δc‖) * |b - a| := by
          have hFb := hF_bd b ⟨hab, le_rfl⟩
          have hFa := hF_bd a ⟨le_rfl, hab⟩
          have hI := intervalIntegral.norm_integral_le_of_norm_le_const (f := R)
            (C := (4 * L + 4 * M) * q₁ ^ 2 / ‖Δc‖) (fun y hy => by
              rw [Set.uIoc_of_le hab] at hy; exact hR_bd y hy)
          linarith
      _ ≤ 4 * M * q₁ ^ 2 / ‖Δc‖ + 4 * M * q₁ ^ 2 / ‖Δc‖ +
            (4 * L + 4 * M) * q₁ ^ 2 / ‖Δc‖ := by
          have hnn : 0 ≤ (4 * L + 4 * M) * q₁ ^ 2 / ‖Δc‖ := by positivity
          rw [abs_of_nonneg (by linarith)]
          linarith [mul_le_of_le_one_right hnn hba]
      _ = (12 * M + 4 * L) * q₁ ^ 2 / ‖Δc‖ := by ring
  have osc_cyl_ibp {a b q₁ q₀ C D : ℝ} (hab : a ≤ b) (hb1 : b ≤ 1)
      (ha0 : 0 ≤ a) (hq₁ : 0 < q₁) (hq₀ : 0 ≤ q₀) (hqle : q₀ ≤ q₁)
      (hΔ : D * q₁ - C * q₀ ≠ 0) :
      ‖∫ y in a..b, ((1 / (q₁ + q₀ * y) ^ 2 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((C + D * y) / (q₁ + q₀ * y)))‖ ≤
        4 / |D * q₁ - C * q₀| := by
    have h := osc_mobius_ibp hab hb1 ha0 hq₁ hq₀ hqle hΔ
      (g := fun y => 1 / (q₁ + q₀ * y) ^ 2)
      (g' := fun y => -2 * q₀ / (q₁ + q₀ * y) ^ 3)
      (fun y hy => by
        have hpos : 0 < q₁ + q₀ * y := by nlinarith [hy.1]
        have hne : q₁ + q₀ * y ≠ 0 := hpos.ne'
        have hlin : HasDerivAt (fun t => q₁ + q₀ * t) q₀ y := by
          simpa using ((hasDerivAt_id y).const_mul q₀).const_add q₁
        have hp := hlin.pow 2
        have hinv := hp.inv (pow_pos hpos 2).ne'
        have h1 : (fun t => 1 / (q₁ + q₀ * t) ^ 2) = fun t => ((q₁ + q₀ * t) ^ 2)⁻¹ :=
          funext fun _ => one_div _
        rw [h1]
        refine hinv.congr_deriv ?_
        dsimp only [Pi.pow_apply]; field_simp [hne]; ring)
      (by
        exact continuousOn_const.div
          ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 3)
          (fun y hy => (pow_pos (by nlinarith [hy.1] : 0 < q₁ + q₀ * y) 3).ne'))
      (M := 1 / q₁ ^ 2)
      (fun y hy => by
        have hpos : 0 < q₁ + q₀ * y := by nlinarith [hy.1]
        have hge : q₁ ≤ q₁ + q₀ * y := by nlinarith [hy.1]
        rw [abs_of_pos (by positivity)]
        exact one_div_le_one_div_of_le (sq_pos_of_pos hq₁) (by nlinarith))
      (L := 2 / q₁ ^ 2)
      (fun y hy => by
        have hpos : 0 < q₁ + q₀ * y := by nlinarith [hy.1]
        have hge : q₁ ≤ q₁ + q₀ * y := by nlinarith [hy.1]
        rw [abs_div, abs_mul, abs_of_pos (pow_pos hpos 3), show |(-2 : ℝ)| = 2 by norm_num,
          abs_of_nonneg hq₀, div_le_div_iff₀ (pow_pos hpos 3) (sq_pos_of_pos hq₁)]
        calc 2 * q₀ * q₁ ^ 2 ≤ 2 * q₁ * q₁ ^ 2 := by nlinarith
          _ = 2 * q₁ ^ 3 := by ring
          _ ≤ 2 * (q₁ + q₀ * y) ^ 3 := by gcongr)
    refine h.trans ?_
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hΔp : 0 < |D * q₁ - C * q₀| := abs_pos.mpr hΔ
    rw [show (12 * (1 / q₁ ^ 2) + 4 * (2 / q₁ ^ 2)) * q₁ ^ 2 = 20 by field_simp [hq₁.ne']; ring]
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * Real.pi * |D * q₁ - C * q₀|) hΔp]
    nlinarith
  refine ⟨isProb_gaussMeasure, gaussMap_eq_cfAlpha_one, gaussMap_iter_eq_cfAlpha, gaussDensity_pos, gaussDensity_le, gaussDensity_ge, gaussMeasure_le_volume, ae_mem_Ioo_gaussMeasure, ae_irrational_gaussMeasure, cylTuple_bounds, cylTuple_det, cylMap_nil, cylMap_singleton, cylMap_cons, cylMap_mem_Ioo, cylMap_sub_abs, cylMap_lip_one, cylWeight_pos, cylWeight_log_lip, hasSum_cylWeight_singleton, cylMap_append, cylWeight_append, transferOp_summable_of_bounded, cylMap_singleton_mem_Icc, measurable_cylMap, measurable_cylWeight, measurable_gaussMap, measurable_transferOp, measurable_transferOp_iter, transferOp_iter_abs_le, transferOp_integral_nonneg, gaussMap_measurePreserving, transferOp_duality_real, transferOp_iter_duality, gaussMixRho_pos, gaussMixRho_lt_one, gaussMixC_pos, transferOp_iter_decay, osc_cyl_ibp, InCone2_bounds⟩

set_option maxHeartbeats 8000000 in
lemma gauss_mixing_bundle :
  let cfAlpha : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x))
  let cfDigit : ℝ → ℕ → ℕ := fun α j => ⌊1 / cfAlpha α j⌋₊
  let convPair2 : ℝ → ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun α =>
    Nat.rec ((0, 1), (1, cfDigit α 0)) (fun j st =>
      (st.2, (cfDigit α (j + 1) * st.2.1 + st.1.1, cfDigit α (j + 1) * st.2.2 + st.1.2)))
  let convPair : ℝ → ℕ → ℕ × ℕ := fun α j => (convPair2 α j).1
  let convP : ℝ → ℕ → ℕ := fun α j => (convPair α j).1
  let convQ : ℝ → ℕ → ℕ := fun α j => (convPair α j).2
  let convQPrev : ℝ → ℕ → ℕ := fun α => Nat.rec 0 (fun j _ => convQ α j)
  let convTheta : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun j th => cfAlpha α (j + 1) * th)
  let convThetaPrev : ℝ → ℕ → ℝ := fun α => Nat.rec 1 (fun j _ => convTheta α j)
  let gaussMap : ℝ → ℝ := fun x => Int.fract (1 / x)
  let gaussDensity : ℝ → ℝ := fun x => (Real.log 2)⁻¹ * (1 + x)⁻¹
  let gaussMeasure : Measure ℝ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (gaussDensity x))
  let cylTuple : List ℕ → ℕ × ℕ × ℕ × ℕ := List.rec (0, 1, 1, 0) (fun d _ st =>
    let (p, q, p', q') := st; (q, d * q + p, q', d * q' + p'))
  let cylMap : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; ((p : ℝ) + (p' : ℝ) * y) / ((q : ℝ) + (q' : ℝ) * y)
  let cylWeight : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; (1 + y) / (((q + p : ℝ) + (q' + p' : ℝ) * y) * ((q : ℝ) + (q' : ℝ) * y))
  let transferOp : (ℝ → ℝ) → ℝ → ℝ := fun g x => ∑' d : ℕ, cylWeight [d + 1] x * g (cylMap [d + 1] x)
  let gaussDelta : ℝ := (1 / 4 : ℝ) * Real.exp (-3 / 2)
  let renormP2 : (ℝ → ℝ) → ℝ → ℝ := fun g x => (transferOp (transferOp g) x - gaussDelta) / (1 - gaussDelta)
  let gaussMixRho : ℝ := Real.sqrt (1 - gaussDelta)
  let gaussMixC : ℝ := (Real.exp 2 - 1) / gaussMixRho
  let InCone2 : (ℝ → ℝ) → Prop := fun g => (∀ x ∈ Icc (0 : ℝ) 1, 0 < g x) ∧ Measurable g ∧ (∫ x, g x ∂gaussMeasure = 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, g x ≤ Real.exp (2 * |x - y|) * g y
  let gaussInvDensity : ℝ → ℝ := fun x => Real.log 2 * (1 + x)
  let cylSet : List ℕ → Set ℝ := fun w => cylMap w '' Ioo (0 : ℝ) 1
  let truncNegLog : ℝ → ℝ → ℝ := fun L x => 1 + min (-Real.log x) L
  (∀ {s : Set ℝ} (hs : MeasurableSet s), (volume.restrict (Ioo (0 : ℝ) 1)).real s ≤ (2 * Real.log 2) * gaussMeasure.real s) ∧
  (∀ {g h : ℝ → ℝ} (hg : InCone2 g) (hh : Measurable h)
    {N : ℝ} (hN : 0 ≤ N) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N) (m : ℕ), |∫ x, g x * h (gaussMap^[m] x) ∂gaussMeasure - ∫ x, h x ∂gaussMeasure| ≤
      gaussMixC * gaussMixRho ^ m * ∫ x, |h x| ∂gaussMeasure) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), Set.InjOn (cylMap w) (Ici (0 : ℝ))) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), cylSet w = Ioo (min (cylMap w 0) (cylMap w 1)) (max (cylMap w 0) (cylMap w 1))) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), MeasurableSet (cylSet w)) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), cylSet w ⊆ Ioo (0 : ℝ) 1) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), (volume (cylSet w)).toReal =
      1 / (((cylTuple w).2.1 : ℝ) * (((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ)))) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational y), Irrational (cylMap w y)) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1), gaussMap^[w.length] (cylMap w y) = y ∧
      ∀ i : Fin w.length, cfDigit (cylMap w y) i.1 = w.get i) ∧
  (∀ {α : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1) (_hirr : Irrational α), ∀ k : ℕ,
      cylTuple (List.ofFn (fun i : Fin k => cfDigit α i.1)) =
        (convP α k, convQ α k,
          (match k with | 0 => 1 | j + 1 => convP α j),
          convQPrev α k)) ∧
  (∀ {w₁ w₂ : List ℕ} (h₁ : ∀ d ∈ w₁, 1 ≤ d) (h₂ : ∀ d ∈ w₂, 1 ≤ d)
    (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂), Disjoint (cylSet w₁) (cylSet w₂)) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), α ∈ cylSet w ↔ ∀ i : Fin w.length, cfDigit α i.1 = w.get i) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {h : ℝ → ℝ} (hh : Measurable h)
    {N : ℝ} (hN : 0 ≤ N) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N) (m : ℕ), |∫ x in cylSet w, h (gaussMap^[w.length + m] x) ∂gaussMeasure -
        (gaussMeasure (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure| ≤
      gaussMixC * gaussMixRho ^ m * (gaussMeasure (cylSet w)).toReal * ∫ x, |h x| ∂gaussMeasure) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {h : ℝ → ℝ} (hh : Measurable h)
    {N : ℝ} (hN : 0 ≤ N) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N) (m : ℕ), |(∫ x in cylSet w, h (gaussMap^[w.length + m] x)) -
        (volume (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure| ≤
      gaussMixC * gaussMixRho ^ m * (volume (cylSet w)).toReal * ∫ x, |h x| ∂gaussMeasure) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {h : ℝ → ℝ} (hh : Measurable h)
    {N : ℝ} (hN : 0 ≤ N) (hh0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, h x ≤ N)
    (m : ℕ), Real.exp (-2) * (volume (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure ≤
        ∫ x in cylSet w, h (gaussMap^[w.length + m] x) ∧
      ∫ x in cylSet w, h (gaussMap^[w.length + m] x) ≤
        Real.exp 2 * (volume (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure) ∧
  (∀ {B : Set ℝ} (hB : MeasurableSet B) (j : ℕ), (volume.restrict (Ioo (0 : ℝ) 1)).real (gaussMap^[j] ⁻¹' B) ≤
      Real.exp 2 * gaussMeasure.real B) ∧
  (∀ (j : ℕ) {L : ℝ} (hL : 1 ≤ L), (volume.restrict (Ioo (0 : ℝ) 1)).real {α | L < (cfDigit α j : ℝ)} ≤
      Real.exp 2 / (Real.log 2 * L)) ∧
  (∀ (d : ℕ) (hd : 1 ≤ d), (1 / (2 * Real.log 2 * ((d : ℝ) + 1) ^ 2) ≤ gaussMeasure.real {α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d}) ∧
      (gaussMeasure.real {α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d} ≤ 1 / (Real.log 2 * (d : ℝ) ^ 2))) ∧
  (∀ {L x : ℝ} (hL : 0 ≤ L) (hx : x ∈ Ioc (0 : ℝ) 1), 1 ≤ truncNegLog L x ∧ truncNegLog L x ≤ 1 + L) ∧
  (∀ {L : ℝ} (hL : 0 ≤ L), InCone2 (fun x => transferOp (truncNegLog L) x / ∫ y, truncNegLog L y ∂gaussMeasure)) ∧
  (∫ x, (-Real.log x) ∂gaussMeasure = Real.pi ^ 2 / (12 * Real.log 2)) ∧
  (Integrable (fun x => -Real.log x) gaussMeasure) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (r : ℕ), |Real.log (convQ α (r + 1) : ℝ) - ∑ j ∈ range (r + 1), (-Real.log (cfAlpha α j))| ≤
      Real.log 2) ∧
  (∀ {L : ℝ} (hL : 0 ≤ L) (i : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1), 1 ≤ truncNegLog L (gaussMap^[i] x) ∧ truncNegLog L (gaussMap^[i] x) ≤ 1 + L) := by
  intro cfAlpha cfDigit convPair2 convPair convP convQ convQPrev convTheta convThetaPrev gaussMap gaussDensity gaussMeasure cylTuple cylMap cylWeight transferOp gaussDelta renormP2 gaussMixRho gaussMixC InCone2 gaussInvDensity cylSet truncNegLog
  obtain ⟨_t_ostrowski_bundle_0, _t_ostrowski_bundle_1, _t_ostrowski_bundle_2, _t_ostrowski_bundle_3, _t_ostrowski_bundle_4, _t_ostrowski_bundle_5, _t_ostrowski_bundle_6, _t_ostrowski_bundle_7, _t_ostrowski_bundle_8, _t_ostrowski_bundle_9, _t_ostrowski_bundle_10, _t_ostrowski_bundle_11, _t_ostrowski_bundle_12, _t_ostrowski_bundle_13, _, _t_ostrowski_bundle_15, _, _⟩ := ostrowski_bundle
  have cfAlpha_irrational : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, 0 < cfAlpha α j ∧ cfAlpha α j < 1 ∧ Irrational (cfAlpha α j) := _t_ostrowski_bundle_0
  have cfDigit_pos : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), 1 ≤ cfDigit α j := _t_ostrowski_bundle_1
  have cfAlpha_rec : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), 1 / cfAlpha α j = (cfDigit α j : ℝ) + cfAlpha α (j + 1) := _t_ostrowski_bundle_2
  have convQ_zero : ∀ {α : ℝ}, convQ α 0 = 1 := _t_ostrowski_bundle_3
  have convP_zero : ∀ {α : ℝ}, convP α 0 = 0 := _t_ostrowski_bundle_4
  have convQ_one : ∀ {α : ℝ}, convQ α 1 = cfDigit α 0 := _t_ostrowski_bundle_5
  have convP_one : ∀ {α : ℝ}, convP α 1 = 1 := _t_ostrowski_bundle_6
  have convQ_succ : ∀ {α : ℝ} (j : ℕ), convQ α (j + 1) = cfDigit α j * convQ α j + convQPrev α j := _t_ostrowski_bundle_7
  have convP_succ : ∀ {α : ℝ} (j : ℕ), convP α (j + 1) = cfDigit α j * convP α j + (match j with | 0 => 1 | k + 1 => convP α k) := _t_ostrowski_bundle_8
  have convQ_pos : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, 0 < convQ α j := _t_ostrowski_bundle_9
  have convQ_mono : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), convQ α j ≤ convQ α (j + 1) := _t_ostrowski_bundle_10
  have convTheta_pos : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, 0 < convTheta α j := _t_ostrowski_bundle_11
  have convTheta_lt_prev : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), convTheta α j < convThetaPrev α j := _t_ostrowski_bundle_12
  have conv_error : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, (convQ α j : ℝ) * α - (convP α j : ℝ) = (-1 : ℝ) ^ j * convTheta α j := _t_ostrowski_bundle_13
  have conv_theta_q_id : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), (convQ α j : ℝ) * convThetaPrev α j + (Nat.cast (convQPrev α j) : ℝ) * convTheta α j = 1 := _t_ostrowski_bundle_15
  obtain ⟨_t_gauss_map_bundle_0, _t_gauss_map_bundle_1, _t_gauss_map_bundle_2, _t_gauss_map_bundle_3, _, _t_gauss_map_bundle_5, _t_gauss_map_bundle_6, _t_gauss_map_bundle_7, _t_gauss_map_bundle_8, _t_gauss_map_bundle_9, _t_gauss_map_bundle_10, _t_gauss_map_bundle_11, _t_gauss_map_bundle_12, _t_gauss_map_bundle_13, _t_gauss_map_bundle_14, _, _t_gauss_map_bundle_16, _t_gauss_map_bundle_17, _t_gauss_map_bundle_18, _t_gauss_map_bundle_19, _t_gauss_map_bundle_20, _t_gauss_map_bundle_21, _t_gauss_map_bundle_22, _t_gauss_map_bundle_23, _t_gauss_map_bundle_24, _t_gauss_map_bundle_25, _t_gauss_map_bundle_26, _t_gauss_map_bundle_27, _t_gauss_map_bundle_28, _t_gauss_map_bundle_29, _t_gauss_map_bundle_30, _t_gauss_map_bundle_31, _t_gauss_map_bundle_32, _t_gauss_map_bundle_33, _t_gauss_map_bundle_34, _t_gauss_map_bundle_35, _t_gauss_map_bundle_36, _t_gauss_map_bundle_37, _t_gauss_map_bundle_38, _t_gauss_map_bundle_39⟩ := gauss_map_bundle
  have isProb_gaussMeasure : IsProbabilityMeasure gaussMeasure := _t_gauss_map_bundle_0
  have gaussMap_eq_cfAlpha_one : ∀ (α : ℝ), gaussMap α = cfAlpha α 1 := _t_gauss_map_bundle_1
  have gaussMap_iter_eq_cfAlpha : ∀ (α : ℝ), ∀ k : ℕ, gaussMap^[k] α = cfAlpha α k := _t_gauss_map_bundle_2
  have gaussDensity_pos : ∀ {x : ℝ} (hx : 0 ≤ x), 0 < gaussDensity x := _t_gauss_map_bundle_3
  have gaussDensity_ge : ∀ {x : ℝ} (hx : x ≤ 1) (hx0 : 0 ≤ x), (2 * Real.log 2)⁻¹ ≤ gaussDensity x := _t_gauss_map_bundle_5
  have gaussMeasure_le_volume : ∀ {s : Set ℝ} (hs : MeasurableSet s), gaussMeasure s ≤ ENNReal.ofReal (Real.log 2)⁻¹ * (volume.restrict (Ioo (0 : ℝ) 1)) s := _t_gauss_map_bundle_6
  have ae_mem_Ioo_gaussMeasure : ∀ᵐ x ∂gaussMeasure, x ∈ Ioo (0 : ℝ) 1 := _t_gauss_map_bundle_7
  have ae_irrational_gaussMeasure : ∀ᵐ x ∂gaussMeasure, Irrational x := _t_gauss_map_bundle_8
  have cylTuple_bounds : ∀ w : List ℕ, (∀ d ∈ w, 1 ≤ d) →
    let (p, q, p', q') := cylTuple w
    0 < q ∧ q' ≤ q ∧ p ≤ q ∧ (w ≠ [] → p' ≤ q' ∧ p' ≤ p ∧ 1 ≤ q') := _t_gauss_map_bundle_9
  have cylTuple_det : ∀ w : List ℕ,
    let (p, q, p', q') := cylTuple w
    (p : ℤ) * q' - (p' : ℤ) * q = (-1 : ℤ) ^ (w.length + 1) := _t_gauss_map_bundle_10
  have cylMap_nil : ∀ (y : ℝ), cylMap [] y = y := _t_gauss_map_bundle_11
  have cylMap_singleton : ∀ (d : ℕ) (y : ℝ), cylMap [d] y = 1 / ((d : ℝ) + y) := _t_gauss_map_bundle_12
  have cylMap_cons : ∀ {d : ℕ} {w : List ℕ} (hd : 1 ≤ d) (hw : ∀ a ∈ w, 1 ≤ a)
    {y : ℝ} (hy : 0 ≤ y), cylMap (d :: w) y = cylMap [d] (cylMap w y) := _t_gauss_map_bundle_13
  have cylMap_mem_Ioo : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1), cylMap w y ∈ Ioo (0 : ℝ) 1 := _t_gauss_map_bundle_14
  have cylMap_lip_one : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y), |cylMap w x - cylMap w y| ≤ |x - y| := _t_gauss_map_bundle_16
  have cylWeight_pos : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ} (hy : 0 ≤ y), 0 < cylWeight w y := _t_gauss_map_bundle_17
  have cylWeight_log_lip : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1), cylWeight w x ≤ Real.exp |x - y| * cylWeight w y := _t_gauss_map_bundle_18
  have hasSum_cylWeight_singleton : ∀ {x : ℝ} (hx : 0 ≤ x), HasSum (fun d : ℕ => cylWeight [d + 1] x) 1 := _t_gauss_map_bundle_19
  have cylMap_append : ∀ {w₁ w₂ : List ℕ} (h₁ : ∀ d ∈ w₁, 1 ≤ d) (h₂ : ∀ d ∈ w₂, 1 ≤ d)
    {y : ℝ} (hy : 0 ≤ y), cylMap (w₁ ++ w₂) y = cylMap w₁ (cylMap w₂ y) := _t_gauss_map_bundle_20
  have cylWeight_append : ∀ {w₁ w₂ : List ℕ} (h₁ : ∀ d ∈ w₁, 1 ≤ d) (h₂ : ∀ d ∈ w₂, 1 ≤ d)
    {y : ℝ} (hy : 0 ≤ y), cylWeight (w₁ ++ w₂) y = cylWeight w₁ (cylMap w₂ y) * cylWeight w₂ y := _t_gauss_map_bundle_21
  have transferOp_summable_of_bounded : ∀ {g : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1), Summable (fun d : ℕ => cylWeight [d + 1] x * g (cylMap [d + 1] x)) := _t_gauss_map_bundle_22
  have cylMap_singleton_mem_Icc : ∀ (d : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1), cylMap [d + 1] x ∈ Icc (0 : ℝ) 1 := _t_gauss_map_bundle_23
  have measurable_cylMap : ∀ (w : List ℕ), Measurable (cylMap w) := _t_gauss_map_bundle_24
  have measurable_cylWeight : ∀ (w : List ℕ), Measurable (cylWeight w) := _t_gauss_map_bundle_25
  have measurable_gaussMap : Measurable gaussMap := _t_gauss_map_bundle_26
  have measurable_transferOp : ∀ {g : ℝ → ℝ} (hg : Measurable g), Measurable (transferOp g) := _t_gauss_map_bundle_27
  have measurable_transferOp_iter : ∀ {g : ℝ → ℝ} (hg : Measurable g), ∀ m : ℕ, Measurable (transferOp^[m] g) := _t_gauss_map_bundle_28
  have transferOp_iter_abs_le : ∀ {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hgb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M), ∀ m : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, |transferOp^[m] g x| ≤ M := _t_gauss_map_bundle_29
  have transferOp_integral_nonneg : ∀ {g : ℝ → ℝ} (hg : Measurable g)
    (hg0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x)
    (hgM : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ M), ∫ x, transferOp g x ∂gaussMeasure = ∫ x, g x ∂gaussMeasure := _t_gauss_map_bundle_30
  have gaussMap_measurePreserving : MeasurePreserving gaussMap gaussMeasure gaussMeasure := _t_gauss_map_bundle_31
  have transferOp_duality_real : ∀ {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hgb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N), ∫ x, transferOp g x * h x ∂gaussMeasure = ∫ x, g x * h (gaussMap x) ∂gaussMeasure := _t_gauss_map_bundle_32
  have transferOp_iter_duality : ∀ {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hgb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N), ∀ m : ℕ, ∫ x, transferOp^[m] g x * h x ∂gaussMeasure =
      ∫ x, g x * h (gaussMap^[m] x) ∂gaussMeasure := _t_gauss_map_bundle_33
  have gaussMixRho_pos : 0 < gaussMixRho := _t_gauss_map_bundle_34
  have gaussMixRho_lt_one : gaussMixRho < 1 := _t_gauss_map_bundle_35
  have gaussMixC_pos : 0 < gaussMixC := _t_gauss_map_bundle_36
  have transferOp_iter_decay : ∀ {g : ℝ → ℝ} (hg : InCone2 g) (m : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1), |transferOp^[m] g x - 1| ≤ gaussMixC * gaussMixRho ^ m := _t_gauss_map_bundle_37
  have osc_cyl_ibp : ∀ {a b q₁ q₀ C D : ℝ} (hab : a ≤ b) (hb1 : b ≤ 1)
    (ha0 : 0 ≤ a) (hq₁ : 0 < q₁) (hq₀ : 0 ≤ q₀) (hqle : q₀ ≤ q₁)
    (hΔ : D * q₁ - C * q₀ ≠ 0), ‖∫ y in a..b, ((1 / (q₁ + q₀ * y) ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((C + D * y) / (q₁ + q₀ * y)))‖ ≤
      4 / |D * q₁ - C * q₀| := _t_gauss_map_bundle_38
  have InCone2_bounds : ∀ {g : ℝ → ℝ} (hg : InCone2 g) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1), Real.exp (-2) ≤ g x ∧ g x ≤ Real.exp 2 := _t_gauss_map_bundle_39
  haveI : IsProbabilityMeasure gaussMeasure := isProb_gaussMeasure
  have gaussInvDensity_pos {x : ℝ} (hx : 0 ≤ x) : 0 < gaussInvDensity x := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [gaussInvDensity]; positivity
  have gaussInvDensity_log_lip {x y : ℝ} (_hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
      gaussInvDensity x ≤ Real.exp |x - y| * gaussInvDensity y := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1y : 0 < 1 + y := by linarith [hy.1]
    have hstep : 1 + x ≤ Real.exp |x - y| * (1 + y) := by
      have hdiff : x - y ≤ |x - y| := le_abs_self _
      have hdiv : (x - y) / (1 + y) ≤ |x - y| := by
        calc (x - y) / (1 + y) ≤ |x - y| / (1 + y) :=
              div_le_div_of_nonneg_right hdiff h1y.le
          _ ≤ |x - y| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith [hy.1])
          _ = |x - y| := div_one _
      have hle : 1 + (x - y) / (1 + y) ≤ Real.exp |x - y| :=
        (by linarith [Real.add_one_le_exp |x - y|] : 1 + (x - y) / (1 + y) ≤ 1 + |x - y|).trans
          (by linarith [Real.add_one_le_exp |x - y|])
      have := mul_le_mul_of_nonneg_right hle h1y.le
      calc 1 + x = (1 + (x - y) / (1 + y)) * (1 + y) := by field_simp [h1y.ne']; ring
        _ ≤ Real.exp |x - y| * (1 + y) := this
    simp only [gaussInvDensity]
    nlinarith
  have setIntegral_Ioo_eq_gauss_h0 {f : ℝ → ℝ} (_hf : Measurable f)
      {M : ℝ} (_hM : 0 ≤ M) (_hfb : ∀ x ∈ Ioo (0 : ℝ) 1, |f x| ≤ M) :
      ∫ x in Ioo (0 : ℝ) 1, f x = ∫ x, gaussInvDensity x * f x ∂gaussMeasure := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_ae : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        gaussDensity x * (gaussInvDensity x * f x) = f x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have h1x : 1 + x ≠ 0 := by linarith [hx.1]
      simp only [gaussDensity, gaussInvDensity]
      field_simp [hlog.ne', h1x]
    dsimp only [gaussMeasure]
    change ∫ x in Ioo (0 : ℝ) 1, f x =
      ∫ x, gaussInvDensity x * f x ∂((volume.restrict (Ioo (0 : ℝ) 1)).withDensity (ENNReal.ofReal ∘ gaussDensity))
    rw [integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp (by
        have : gaussDensity = fun x => (Real.log 2)⁻¹ * (1 + x)⁻¹ := rfl
        rw [this]; fun_prop))
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h_ae] with x hx hxeq
    rw [smul_eq_mul, Function.comp_apply, ENNReal.toReal_ofReal (gaussDensity_pos hx.1.le).le, hxeq]
  have volume_restrict_Ioo_le_gauss {s : Set ℝ} (hs : MeasurableSet s) :
      (volume.restrict (Ioo (0 : ℝ) 1)) s ≤ ENNReal.ofReal (2 * Real.log 2) * gaussMeasure s := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [gaussMeasure]; rw [ withDensity_apply _ hs]
    have h1 : (volume.restrict (Ioo (0 : ℝ) 1)) s =
        ∫⁻ _ in s, (1 : ℝ≥0∞) ∂(volume.restrict (Ioo (0 : ℝ) 1)) := by rw [setLIntegral_one]
    rw [h1]
    have hgd_m : Measurable (fun x => ENNReal.ofReal (gaussDensity x)) :=
      ENNReal.measurable_ofReal.comp (by
        have : gaussDensity = fun x => (Real.log 2)⁻¹ * (1 + x)⁻¹ := rfl
        rw [this]; fun_prop)
    rw [← lintegral_const_mul (ENNReal.ofReal (2 * Real.log 2)) hgd_m]
    refine lintegral_mono_ae ?_
    have hmem : ∀ᵐ x ∂((volume.restrict (Ioo (0 : ℝ) 1)).restrict s), x ∈ Ioo (0 : ℝ) 1 :=
      Measure.ae_mono' (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
        (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hmem] with x hx
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.log 2), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hge := gaussDensity_ge hx.2.le hx.1.le
    calc (1 : ℝ) = (2 * Real.log 2) * (2 * Real.log 2)⁻¹ := by field_simp [hlog.ne']
      _ ≤ (2 * Real.log 2) * gaussDensity x := mul_le_mul_of_nonneg_left hge (by positivity)
  have volume_restrict_Ioo_real_le_gauss {s : Set ℝ} (hs : MeasurableSet s) :
      (volume.restrict (Ioo (0 : ℝ) 1)).real s ≤ (2 * Real.log 2) * gaussMeasure.real s := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (volume_restrict_Ioo_le_gauss hs)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
    simpa only [measureReal_def] using h
  have psi_mixing_cone_func {g h : ℝ → ℝ} (hg : InCone2 g) (hh : Measurable h)
      {N : ℝ} (hN : 0 ≤ N) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N) (m : ℕ) :
      |∫ x, g x * h (gaussMap^[m] x) ∂gaussMeasure - ∫ x, h x ∂gaussMeasure| ≤
        gaussMixC * gaussMixRho ^ m * ∫ x, |h x| ∂gaussMeasure := by
    have hgb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ Real.exp 2 := fun x hx => by
      rw [abs_of_pos (hg.1 x hx)]; exact (InCone2_bounds hg hx).2
    rw [← transferOp_iter_duality hg.2.1 hh (Real.exp_pos 2).le hN hgb hhb m]
    have hint_Ph : Integrable (fun x => transferOp^[m] g x * h x) gaussMeasure := by
      refine Integrable.of_bound
        ((measurable_transferOp_iter hg.2.1 m).mul hh).aestronglyMeasurable
        (Real.exp 2 * N) ?_
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
      have hxc := Ioo_subset_Icc_self hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (transferOp_iter_abs_le (Real.exp_pos 2).le hgb m x hxc)
        (hhb x hxc) (abs_nonneg _) (Real.exp_pos 2).le
    have hint_h : Integrable h gaussMeasure := Integrable.of_bound hh.aestronglyMeasurable N (by
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
      rw [Real.norm_eq_abs]; exact hhb x (Ioo_subset_Icc_self hx))
    have hsub : (∫ x, transferOp^[m] g x * h x ∂gaussMeasure) - ∫ x, h x ∂gaussMeasure =
        ∫ x, (transferOp^[m] g x - 1) * h x ∂gaussMeasure := by
      rw [← integral_sub hint_Ph hint_h]
      exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
    rw [hsub]
    have hint_abs : Integrable (fun x => |(transferOp^[m] g x - 1) * h x|) gaussMeasure := by
      refine Integrable.of_bound
        (((measurable_transferOp_iter hg.2.1 m).sub measurable_const).mul hh).abs.aestronglyMeasurable
        (gaussMixC * gaussMixRho ^ m * N) ?_
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
      have hxc := Ioo_subset_Icc_self hx
      rw [Real.norm_eq_abs, abs_abs, abs_mul]
      exact mul_le_mul (transferOp_iter_decay hg m hxc) (hhb x hxc) (abs_nonneg _)
        (mul_nonneg gaussMixC_pos.le (pow_nonneg gaussMixRho_pos.le m))
    calc |∫ x, (transferOp^[m] g x - 1) * h x ∂gaussMeasure|
        ≤ ∫ x, |(transferOp^[m] g x - 1) * h x| ∂gaussMeasure := abs_integral_le_integral_abs
      _ ≤ ∫ x, (gaussMixC * gaussMixRho ^ m) * |h x| ∂gaussMeasure := by
          refine integral_mono_ae hint_abs (hint_h.abs.const_mul _) ?_
          filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (transferOp_iter_decay hg m (Ioo_subset_Icc_self hx))
            (abs_nonneg _)
      _ = gaussMixC * gaussMixRho ^ m * ∫ x, |h x| ∂gaussMeasure := integral_const_mul _ _
  have gaussInvDensity_mem_cone : InCone2 gaussInvDensity := by
    have hint : ∫ x, gaussInvDensity x ∂gaussMeasure = 1 := by
      have h := setIntegral_Ioo_eq_gauss_h0 (f := fun _ => (1 : ℝ)) measurable_const zero_le_one
        (fun _ _ => by norm_num)
      simpa [Real.volume_Ioo] using h.symm
    refine ⟨fun x hx => gaussInvDensity_pos hx.1, ?_, hint, fun x hx y hy => ?_⟩
    · have : gaussInvDensity = fun x => Real.log 2 * (1 + x) := rfl
      rw [this]; fun_prop
    · exact (gaussInvDensity_log_lip hx hy).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [abs_nonneg (x - y)]))
          (gaussInvDensity_pos hy.1).le)
  have integral_vol_gaussMap_approx {h : ℝ → ℝ} (hh : Measurable h)
      {N : ℝ} (hN : 0 ≤ N) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N) (m : ℕ) :
      |(∫ x in Ioo (0 : ℝ) 1, h (gaussMap^[m] x)) - ∫ x, h x ∂gaussMeasure| ≤
        gaussMixC * gaussMixRho ^ m * ∫ x, |h x| ∂gaussMeasure := by
    have heq := setIntegral_Ioo_eq_gauss_h0 (f := fun x => h (gaussMap^[m] x))
      (hh.comp (measurable_gaussMap.iterate m)) hN
      (fun x hx => by
        cases m with
        | zero => exact hhb x (Ioo_subset_Icc_self hx)
        | succ k =>
            rw [Function.iterate_succ_apply']
            exact hhb _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
    have h1 := psi_mixing_cone_func gaussInvDensity_mem_cone hh hN hhb m
    rw [← heq] at h1
    exact h1
  have cylMap_sub_eq {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      cylMap w x - cylMap w y =
        ((-1 : ℝ) ^ w.length * (x - y)) /
          ((((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ) * x) *
           (((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ) * y)) := by
    have hb := cylTuple_bounds w hw
    have hdet := cylTuple_det w
    rcases hct : cylTuple w with ⟨p, q, p', q'⟩
    rw [hct] at hb hdet
    have hq : (0 : ℝ) < q := by exact_mod_cast hb.1
    have hq' : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have hdx : 0 < (q : ℝ) + (q' : ℝ) * x := by nlinarith
    have hdy : 0 < (q : ℝ) + (q' : ℝ) * y := by nlinarith
    have hdr : (p : ℝ) * q' - (p' : ℝ) * q = (-1 : ℝ) ^ (w.length + 1) := by exact_mod_cast hdet
    have hpow : (-1 : ℝ) ^ (w.length + 1) = -((-1 : ℝ) ^ w.length) := by ring
    simp only [cylMap, hct]
    field_simp [hdx.ne', hdy.ne']
    rw [hpow] at hdr
    linear_combination -(x - y) * hdr
  have cylMap_strictMono_even {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (he : Even w.length) :
      StrictMonoOn (cylMap w) (Ici (0 : ℝ)) := by
    intro x hx y hy hxy
    have h := cylMap_sub_eq hw hx hy
    rw [he.neg_one_pow, one_mul] at h
    have hq : (0 : ℝ) < (cylTuple w).2.1 := by exact_mod_cast (cylTuple_bounds w hw).1
    have hq' : (0 : ℝ) ≤ (cylTuple w).2.2.2 := Nat.cast_nonneg _
    have hden : 0 < (((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ) * x) *
        (((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ) * y) := by
      apply mul_pos <;> nlinarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]
    have hneg : cylMap w x - cylMap w y < 0 := by
      rw [h]; exact div_neg_of_neg_of_pos (by linarith) hden
    linarith
  have cylMap_strictAnti_odd {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (ho : Odd w.length) :
      StrictAntiOn (cylMap w) (Ici (0 : ℝ)) := by
    intro x hx y hy hxy
    have h := cylMap_sub_eq hw hx hy
    rw [ho.neg_one_pow, neg_one_mul] at h
    have hq : (0 : ℝ) < (cylTuple w).2.1 := by exact_mod_cast (cylTuple_bounds w hw).1
    have hq' : (0 : ℝ) ≤ (cylTuple w).2.2.2 := Nat.cast_nonneg _
    have hden : 0 < (((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ) * x) *
        (((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ) * y) := by
      apply mul_pos <;> nlinarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]
    have hpos : 0 < cylMap w x - cylMap w y := by
      rw [h]; exact div_pos (by linarith) hden
    linarith
  have cylMap_injOn {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) : Set.InjOn (cylMap w) (Ici (0 : ℝ)) := by
    rcases Nat.even_or_odd w.length with he | ho
    · exact (cylMap_strictMono_even hw he).injOn
    · exact (cylMap_strictAnti_odd hw ho).injOn
  have cylMap_continuousOn {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) : ContinuousOn (cylMap w) (Icc (0 : ℝ) 1) := by
    have hb := cylTuple_bounds w hw
    rcases hct : cylTuple w with ⟨p, q, p', q'⟩
    rw [hct] at hb
    have hq : (0 : ℝ) < q := by exact_mod_cast hb.1
    have hq' : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have : cylMap w = fun y => ((p : ℝ) + (p' : ℝ) * y) / ((q : ℝ) + (q' : ℝ) * y) := by
      funext y; simp only [cylMap, hct]
    rw [this]
    exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (fun y hy => by change (q : ℝ) + (q' : ℝ) * y ≠ 0; nlinarith [hy.1])
  have cylSet_eq_Ioo {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) :
      cylSet w = Ioo (min (cylMap w 0) (cylMap w 1)) (max (cylMap w 0) (cylMap w 1)) := by
    ext z
    simp only [cylSet, Set.mem_image, Set.mem_Ioo]
    have hcont := cylMap_continuousOn hw
    rcases Nat.even_or_odd w.length with he | ho
    · have hm := cylMap_strictMono_even hw he
      have hlt : cylMap w 0 < cylMap w 1 := hm (by norm_num) (by norm_num) (by norm_num)
      rw [min_eq_left hlt.le, max_eq_right hlt.le]
      constructor
      · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
        exact ⟨hm (by norm_num) hy0.le hy0, hm hy0.le (by norm_num) hy1⟩
      · rintro ⟨h0, h1⟩
        have hivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont
        obtain ⟨y, ⟨hy0, hy1⟩, hyeq⟩ := hivt ⟨h0.le, h1.le⟩
        refine ⟨y, ⟨?_, ?_⟩, hyeq⟩
        · exact lt_of_le_of_ne hy0 (fun h => by subst h; linarith)
        · exact lt_of_le_of_ne hy1 (fun h => by subst h; linarith)
    · have ha := cylMap_strictAnti_odd hw ho
      have hlt : cylMap w 1 < cylMap w 0 := ha (by norm_num) (by norm_num) (by norm_num)
      rw [min_eq_right hlt.le, max_eq_left hlt.le]
      constructor
      · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
        exact ⟨ha hy0.le (by norm_num) hy1, ha (by norm_num) hy0.le hy0⟩
      · rintro ⟨h1, h0⟩
        have hivt := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont
        obtain ⟨y, ⟨hy0, hy1⟩, hyeq⟩ := hivt ⟨h1.le, h0.le⟩
        refine ⟨y, ⟨?_, ?_⟩, hyeq⟩
        · exact lt_of_le_of_ne hy0 (fun h => by subst h; linarith)
        · exact lt_of_le_of_ne hy1 (fun h => by subst h; linarith)
  have measurableSet_cylSet {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) : MeasurableSet (cylSet w) := by
    rw [cylSet_eq_Ioo hw]; exact measurableSet_Ioo
  have cylSet_subset_Ioo {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) : cylSet w ⊆ Ioo (0 : ℝ) 1 := by
    rintro _ ⟨y, hy, rfl⟩; exact cylMap_mem_Ioo hw hy
  have volume_cylSet {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) :
      (volume (cylSet w)).toReal =
        1 / (((cylTuple w).2.1 : ℝ) * (((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ))) := by
    have hsub := cylMap_sub_eq hw (x := 1) (y := 0) (by norm_num) (by norm_num)
    have hq : (0 : ℝ) < (cylTuple w).2.1 := by exact_mod_cast (cylTuple_bounds w hw).1
    have hq' : (0 : ℝ) ≤ (cylTuple w).2.2.2 := Nat.cast_nonneg _
    rw [cylSet_eq_Ioo hw, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max))]
    rw [show max (cylMap w 0) (cylMap w 1) - min (cylMap w 0) (cylMap w 1) =
        |cylMap w 1 - cylMap w 0| by
      rcases le_total (cylMap w 0) (cylMap w 1) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]
      · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]; ring]
    rw [hsub, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      show |(1 : ℝ) - 0| = 1 by norm_num, mul_zero, add_zero, mul_one,
      abs_of_pos (by positivity : 0 < (((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ)) *
        ((cylTuple w).2.1 : ℝ))]
    ring
  have volume_cylSet_pos {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) : 0 < (volume (cylSet w)).toReal := by
    rw [volume_cylSet hw]
    have hq : (0 : ℝ) < (cylTuple w).2.1 := by exact_mod_cast (cylTuple_bounds w hw).1
    have hq' : (0 : ℝ) ≤ (cylTuple w).2.2.2 := Nat.cast_nonneg _
    positivity
  have volume_cylSet_bounds {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) :
      1 / (2 * ((cylTuple w).2.1 : ℝ) ^ 2) ≤ (volume (cylSet w)).toReal ∧
        (volume (cylSet w)).toReal ≤ 1 / ((cylTuple w).2.1 : ℝ) ^ 2 := by
    rw [volume_cylSet hw]
    have hb := cylTuple_bounds w hw
    have hq : (0 : ℝ) < (cylTuple w).2.1 := by exact_mod_cast hb.1
    have hq'0 : (0 : ℝ) ≤ (cylTuple w).2.2.2 := Nat.cast_nonneg _
    have hq'q : ((cylTuple w).2.2.2 : ℝ) ≤ ((cylTuple w).2.1 : ℝ) := by exact_mod_cast hb.2.1
    constructor
    · exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    · exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have gaussMeasure_cylSet_pos {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) :
      0 < (gaussMeasure (cylSet w)).toReal := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hle := volume_restrict_Ioo_real_le_gauss (measurableSet_cylSet hw)
    have hveq : (volume.restrict (Ioo (0 : ℝ) 1)).real (cylSet w) = (volume (cylSet w)).toReal := by
      simp only [measureReal_def, Measure.restrict_apply (measurableSet_cylSet hw),
        Set.inter_eq_left.mpr (cylSet_subset_Ioo hw)]
    rw [hveq] at hle
    have hvp := volume_cylSet_pos hw
    simp only [measureReal_def] at hle
    nlinarith
  have cylMap_singleton_eq_iff {d : ℕ} {y : ℝ} (hd : 1 ≤ d) (hy : y ∈ Ioo (0 : ℝ) 1) :
      gaussMap (cylMap [d] y) = y ∧ ⌊1 / cylMap [d] y⌋₊ = d := by
    rw [cylMap_singleton]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hden : 0 < (d : ℝ) + y := by linarith [hy.1]
    have hinv : 1 / (1 / ((d : ℝ) + y)) = (d : ℝ) + y := by field_simp [hden.ne']
    constructor
    · simp only [gaussMap, hinv]
      rw [add_comm, Int.fract_add_natCast, Int.fract_eq_self.mpr ⟨hy.1.le, hy.2⟩]
    · rw [hinv]
      exact Nat.floor_eq_iff hden.le |>.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have cylMap_irrational {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
      (hirr : Irrational y) : Irrational (cylMap w y) := by
    induction w with
    | nil => simpa [cylMap_nil] using hirr
    | cons d rest ih =>
        have hd : 1 ≤ d := hw d (by simp)
        have hrest : ∀ a ∈ rest, 1 ≤ a := fun a ha => hw a (List.mem_cons_of_mem _ ha)
        have hi := ih hrest
        have hm := cylMap_mem_Ioo hrest hy
        rw [cylMap_cons hd hrest hy.1.le, cylMap_singleton]
        intro ⟨q, hq⟩
        have hden : (d : ℝ) + cylMap rest y ≠ 0 := by
          have : (1 : ℝ) ≤ d := by exact_mod_cast hd
          linarith [hm.1]
        apply hi
        refine ⟨1 / q - (d : ℚ), ?_⟩
        have hqne : (q : ℝ) ≠ 0 := by
          intro h; have hq0 := hq; rw [h] at hq0
          have hd_pos : (0 : ℝ) < (d : ℝ) + cylMap rest y := by
            have : (1 : ℝ) ≤ d := by exact_mod_cast hd
            linarith [hm.1]
          exact (one_div_pos.mpr hd_pos).ne' hq0.symm
        push_cast
        have : 1 / (q : ℝ) = (d : ℝ) + cylMap rest y := by
          rw [hq]; field_simp [hden]
        linarith
  have cylMap_cfAlpha_and_digits {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ}
      (hy : y ∈ Ioo (0 : ℝ) 1) :
      gaussMap^[w.length] (cylMap w y) = y ∧
        ∀ i : Fin w.length, cfDigit (cylMap w y) i.1 = w.get i := by
    induction w with
    | nil => simp [cylMap_nil]
    | cons d rest ih =>
        have hd : 1 ≤ d := hw d (by simp)
        have hrest : ∀ a ∈ rest, 1 ≤ a := fun a ha => hw a (List.mem_cons_of_mem _ ha)
        have ⟨hT_rest, hdig_rest⟩ := ih hrest
        have hm := cylMap_mem_Ioo hrest hy
        have ⟨hT1, hdig0⟩ := cylMap_singleton_eq_iff hd hm
        rw [cylMap_cons hd hrest hy.1.le]
        constructor
        · rw [List.length_cons, Function.iterate_succ_apply, hT1, hT_rest]
        · intro i
          cases hi : i.1 with
          | zero =>
              simp only [cfDigit, cfAlpha, List.get_eq_getElem]
              simpa [hi] using hdig0
          | succ k =>
              have hk : k < rest.length := by have := i.2; simp only [List.length_cons] at this; omega
              have hcf : cfAlpha (cylMap [d] (cylMap rest y)) (k + 1) =
                  cfAlpha (cylMap rest y) k := by
                rw [← gaussMap_iter_eq_cfAlpha _ (k + 1), Function.iterate_succ_apply, hT1, gaussMap_iter_eq_cfAlpha]
              change cfDigit (cylMap [d] (cylMap rest y)) (k + 1) = _
              dsimp only [cfDigit]; rw [hcf, show ⌊1 / cfAlpha (cylMap rest y) k⌋₊ = cfDigit (cylMap rest y) k from rfl, hdig_rest ⟨k, hk⟩]
              simp [List.get_eq_getElem, hi]
  let rec cfAlpha_cylMap_eq_cylMap {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
      ∀ k : ℕ, k ≤ w.length → cfAlpha (cylMap w y) k = cylMap (w.drop k) y
    | 0, _ => by simp [cfAlpha]
    | k + 1, hk => by
        cases w with
        | nil => simp at hk
        | cons d rest =>
            have hd : 1 ≤ d := hw d (by simp)
            have hrest : ∀ a ∈ rest, 1 ≤ a := fun a ha => hw a (List.mem_cons_of_mem _ ha)
            have hm := cylMap_mem_Ioo hrest hy
            have hT1 := (cylMap_singleton_eq_iff hd hm).1
            rw [cylMap_cons hd hrest hy.1.le, ← gaussMap_iter_eq_cfAlpha _ (k + 1),
              Function.iterate_succ_apply, hT1, gaussMap_iter_eq_cfAlpha]
            exact cfAlpha_cylMap_eq_cylMap hrest hy k (by simp at hk; omega)
  let rec cylMap_digits_eq_self {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) :
      ∀ k : ℕ,
        cylMap (List.ofFn (fun i : Fin k => cfDigit α i.1)) (cfAlpha α k) = α
    | 0 => by simp [cylMap_nil, cfAlpha]
    | k + 1 => by
        have hα_next := cfAlpha_irrational hα0 hα1 hirr 1
        have hih := cylMap_digits_eq_self hα_next.1 hα_next.2.1 hα_next.2.2 k
        have hof : List.ofFn (fun i : Fin (k + 1) => cfDigit α i.1) =
            cfDigit α 0 :: List.ofFn (fun i : Fin k => cfDigit (cfAlpha α 1) i.1) := by
          rw [List.ofFn_succ]
          congr 1
          refine List.ext_get (by simp) fun i h1 h2 => ?_
          have h : cfAlpha (cfAlpha α 1) i = cfAlpha α (i + 1) := by
            rw [← gaussMap_iter_eq_cfAlpha, ← gaussMap_eq_cfAlpha_one,
              ← Function.iterate_succ_apply, gaussMap_iter_eq_cfAlpha]
          simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.val_succ, cfDigit, h]
        rw [hof]
        have hpos0 : 1 ≤ cfDigit α 0 := cfDigit_pos hα0 hα1 hirr 0
        have hposr : ∀ d ∈ List.ofFn (fun i : Fin k => cfDigit (cfAlpha α 1) i.1), 1 ≤ d := by
          intro d hd
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
          exact cfDigit_pos hα_next.1 hα_next.2.1 hα_next.2.2 i.1
        have hck : cfAlpha (cfAlpha α 1) k = cfAlpha α (k + 1) := by
          rw [← gaussMap_iter_eq_cfAlpha, ← gaussMap_eq_cfAlpha_one,
            ← Function.iterate_succ_apply, gaussMap_iter_eq_cfAlpha]
        rw [← hck, cylMap_cons hpos0 hposr (cfAlpha_irrational hα_next.1 hα_next.2.1 hα_next.2.2 k).1.le,
          hih, cylMap_singleton]
        have hrec := cfAlpha_rec hα0 hα1 hirr 0
        have hrec_eq : 1 / α = (cfDigit α 0 : ℝ) + cfAlpha α 1 := hrec
        rw [← hrec_eq]; field_simp [hα0.ne']
  have cylTuple_eq_convPair {α : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1) (_hirr : Irrational α) :
      ∀ k : ℕ,
        cylTuple (List.ofFn (fun i : Fin k => cfDigit α i.1)) =
          (convP α k, convQ α k,
            (match k with | 0 => 1 | j + 1 => convP α j),
            convQPrev α k) := by
    intro k
    induction k with
    | zero => simp [cylTuple, convP_zero, convQ_zero, convQPrev]
    | succ k ih =>
        have hsnoc : ∀ (w : List ℕ) (d : ℕ),
            cylTuple (w ++ [d]) =
              let (p, q, p', q') := cylTuple w
              (d * p + p', d * q + q', p, q) := by
          intro w d
          induction w with
          | nil => simp [cylTuple]
          | cons a rest ihr =>
              simp only [List.cons_append]
              rw [show cylTuple (a :: (rest ++ [d])) = (let (p, q, p', q') := cylTuple (rest ++ [d]); (q, a * q + p, q', a * q' + p')) from rfl, show cylTuple (a :: rest) = (let (p, q, p', q') := cylTuple rest; (q, a * q + p, q', a * q' + p')) from rfl, ihr]
              rcases cylTuple rest with ⟨p, q, p', q'⟩
              dsimp only
              refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring
        have hof : List.ofFn (fun i : Fin (k + 1) => cfDigit α i.1) =
            List.ofFn (fun i : Fin k => cfDigit α i.1) ++ [cfDigit α k] := by
          rw [List.ofFn_succ']; simp
        rw [hof, hsnoc, ih]
        dsimp only
        cases k with
        | zero => simp [convP_zero, convQ_zero, convP_one, convQ_one, convQPrev]
        | succ j =>
            simp only [convQPrev]
            rw [convP_succ (j + 1), convQ_succ (j + 1)]
  have cylSet_disjoint_of_ne {w₁ w₂ : List ℕ} (h₁ : ∀ d ∈ w₁, 1 ≤ d) (h₂ : ∀ d ∈ w₂, 1 ≤ d)
      (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂) :
      Disjoint (cylSet w₁) (cylSet w₂) := by
    rw [Set.disjoint_left]
    rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
    apply hne
    have hd1 := (cylMap_cfAlpha_and_digits h₁ hy₁).2
    have hd2 := (cylMap_cfAlpha_and_digits h₂ hy₂).2
    refine List.ext_get hlen fun i h1 h2 => ?_
    rw [← hd1 ⟨i, h1⟩, ← hd2 ⟨i, h2⟩, heq]
  let rec cylMap_singleton_mem_cylSet_iff {d : ℕ} {w : List ℕ} (hd : 1 ≤ d) (hw : ∀ a ∈ w, 1 ≤ a)
      {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
      cylMap [d] y ∈ cylSet w ↔
        match w with
        | [] => True
        | d' :: rest => d = d' ∧ y ∈ cylSet rest := by
    cases w with
    | nil =>
        have h : cylSet [] = Ioo (0 : ℝ) 1 := by simp [cylSet, cylMap_nil]
        rw [h]; exact iff_of_true (cylMap_mem_Ioo (w := [d]) (by simp [hd]) hy) trivial
    | cons d' rest =>
        have hd' : 1 ≤ d' := hw d' (by simp)
        have hrest : ∀ a ∈ rest, 1 ≤ a := fun a ha => hw a (List.mem_cons_of_mem _ ha)
        constructor
        · rintro ⟨z, hz, heq⟩
          rw [cylMap_cons hd' hrest hz.1.le] at heq
          have h1 := cylMap_singleton_eq_iff hd hy
          have h2 := cylMap_singleton_eq_iff hd' (cylMap_mem_Ioo hrest hz)
          have hd_eq : d = d' := by rw [← h1.2, ← h2.2, heq]
          have hy_eq : y = cylMap rest z := by rw [← h1.1, ← h2.1, heq]
          exact ⟨hd_eq, ⟨z, hz, hy_eq.symm⟩⟩
        · rintro ⟨rfl, z, hz, rfl⟩
          exact ⟨z, hz, cylMap_cons hd hrest hz.1.le⟩
  have transferOp_cyl_indicator {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (g : ℝ → ℝ)
      {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
      transferOp^[w.length] ((cylSet w).indicator g) y = cylWeight w y * g (cylMap w y) := by
    induction w generalizing g y with
    | nil =>
        have h : cylSet [] = Ioo (0 : ℝ) 1 := by simp [cylSet, cylMap_nil]
        rw [h]
        simp only [List.length_nil, Function.iterate_zero_apply, cylMap_nil,
          Set.indicator_of_mem hy, cylWeight, cylTuple, Nat.cast_one, Nat.cast_zero, add_zero,
          zero_add, zero_mul, one_mul, mul_one]
        rw [div_self (by linarith [hy.1]), one_mul]
    | cons d rest ih =>
        have hd : 1 ≤ d := hw d (by simp)
        have hrest : ∀ a ∈ rest, 1 ≤ a := fun a ha => hw a (List.mem_cons_of_mem _ ha)
        have hstep : ∀ z ∈ Ioo (0 : ℝ) 1,
            transferOp ((cylSet (d :: rest)).indicator g) z =
              (cylSet rest).indicator (fun u => cylWeight [d] u * g (cylMap [d] u)) z := by
          intro z hz
          simp only [transferOp]
          have hzero : ∀ k : ℕ, k ≠ d - 1 →
              cylWeight [k + 1] z * (cylSet (d :: rest)).indicator g (cylMap [k + 1] z) = 0 := by
            intro k hk
            have hne : k + 1 ≠ d := by omega
            have hnot : cylMap [k + 1] z ∉ cylSet (d :: rest) := by
              rw [cylMap_singleton_mem_cylSet_iff (Nat.succ_pos k) hw hz]; exact fun h => hne h.1
            simp [Set.indicator_of_notMem hnot]
          rw [tsum_eq_single (d - 1) hzero]
          have hdeq : d - 1 + 1 = d := by omega
          rw [hdeq]
          by_cases hzm : z ∈ cylSet rest
          · have hmem : cylMap [d] z ∈ cylSet (d :: rest) := by
              rw [cylMap_singleton_mem_cylSet_iff hd hw hz]; exact ⟨rfl, hzm⟩
            simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hzm]
          · have hnot : cylMap [d] z ∉ cylSet (d :: rest) := by
              rw [cylMap_singleton_mem_cylSet_iff hd hw hz]; exact fun h => hzm h.2
            simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hzm]
        rw [List.length_cons, Function.iterate_succ_apply]
        have hcongr : ∀ m : ℕ, ∀ (f₁ f₂ : ℝ → ℝ), (∀ z ∈ Ioo (0 : ℝ) 1, f₁ z = f₂ z) →
            ∀ z ∈ Ioo (0 : ℝ) 1, transferOp^[m] f₁ z = transferOp^[m] f₂ z := by
          intro m
          induction m with
          | zero => intro f₁ f₂ h z hz; exact h z hz
          | succ m ihm =>
              intro f₁ f₂ h z hz
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              simp only [transferOp]
              exact tsum_congr fun k => by
                rw [ihm f₁ f₂ h _ (cylMap_mem_Ioo (w := [k + 1]) (by simp) hz)]
        rw [hcongr rest.length _ _ hstep y hy,
          ih hrest (fun u => cylWeight [d] u * g (cylMap [d] u)) hy]
        have hw_app := cylWeight_append (w₁ := [d]) (w₂ := rest) (by simp [hd]) hrest hy.1.le
        have hm_app := cylMap_append (w₁ := [d]) (w₂ := rest) (by simp [hd]) hrest hy.1.le
        simp only [List.singleton_append] at hw_app hm_app
        rw [hw_app, hm_app]; ring
  have mem_cylSet_iff_digits {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {α : ℝ}
      (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) :
      α ∈ cylSet w ↔ ∀ i : Fin w.length, cfDigit α i.1 = w.get i := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (cylMap_cfAlpha_and_digits hw hy).2
    · intro hdig
      have heq : List.ofFn (fun i : Fin w.length => cfDigit α i.1) = w := by
        refine List.ext_get (by simp) fun i h1 h2 => ?_
        simpa using hdig ⟨i, h2⟩
      refine ⟨cfAlpha α w.length, ?_, ?_⟩
      · have h := cfAlpha_irrational hα0 hα1 hirr w.length; exact ⟨h.1, h.2.1⟩
      · rw [← heq]
        simpa only [List.length_ofFn] using cylMap_digits_eq_self hα0 hα1 hirr w.length
  have cylDensity_gauss_mem_cone {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) :
      InCone2 (fun y => cylWeight w y / (gaussMeasure (cylSet w)).toReal) := by
    set Z := (gaussMeasure (cylSet w)).toReal
    have hZ : 0 < Z := gaussMeasure_cylSet_pos hw
    have h1 := transferOp_iter_duality (g := (cylSet w).indicator fun _ => 1) (h := fun _ => 1)
      (measurable_const.indicator (measurableSet_cylSet hw)) measurable_const zero_le_one zero_le_one
      (fun x _ => by by_cases hx : x ∈ cylSet w <;> simp [hx]) (fun _ _ => by norm_num) w.length
    have hL : ∫ y, transferOp^[w.length] ((cylSet w).indicator fun _ => 1) y * 1 ∂gaussMeasure =
        ∫ y, cylWeight w y ∂gaussMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_Ioo_gaussMeasure] with y hy
      rw [mul_one, transferOp_cyl_indicator hw _ hy, mul_one]
    have hR : ∫ x, (cylSet w).indicator (fun _ => 1) x * 1 ∂gaussMeasure = Z := by
      have h := integral_indicator_one (μ := gaussMeasure) (measurableSet_cylSet hw)
      simpa only [mul_one, Pi.one_def, measureReal_def] using h
    rw [hL, hR] at h1
    refine ⟨fun y hy => div_pos (cylWeight_pos hw hy.1) hZ,
      (measurable_cylWeight w).div_const Z,
      by rw [integral_div, h1, div_self hZ.ne'],
      fun x hx y hy => ?_⟩
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right
      ((cylWeight_log_lip hw hx hy).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [abs_nonneg (x - y)]))
          (cylWeight_pos hw hy.1).le)) hZ.le
  have cylDensity_vol_mem_cone {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) :
      InCone2 (fun y => cylWeight w y * gaussInvDensity (cylMap w y) / (volume (cylSet w)).toReal) := by
    set Z := (volume (cylSet w)).toReal
    have hZ : 0 < Z := volume_cylSet_pos hw
    have hM : 0 ≤ 2 * Real.log 2 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    have hgid_meas : Measurable gaussInvDensity := by
      have : gaussInvDensity = fun x => Real.log 2 * (1 + x) := rfl; rw [this]; fun_prop
    have h1 := transferOp_iter_duality
      (g := (cylSet w).indicator gaussInvDensity) (h := fun _ => 1)
      (hgid_meas.indicator (measurableSet_cylSet hw))
      measurable_const hM zero_le_one
      (fun x hx => by
        by_cases hxm : x ∈ cylSet w
        · rw [Set.indicator_of_mem hxm, abs_of_pos (gaussInvDensity_pos hx.1)]
          simp only [gaussInvDensity]; nlinarith [hx.2, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
        · simp [hxm, hM])
      (fun _ _ => by norm_num) w.length
    have hL : ∫ y, transferOp^[w.length] ((cylSet w).indicator gaussInvDensity) y * 1 ∂gaussMeasure =
        ∫ y, cylWeight w y * gaussInvDensity (cylMap w y) ∂gaussMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_Ioo_gaussMeasure] with y hy
      rw [mul_one, transferOp_cyl_indicator hw gaussInvDensity hy]
    have hR : ∫ x, (cylSet w).indicator gaussInvDensity x * 1 ∂gaussMeasure = Z := by
      have hs := setIntegral_Ioo_eq_gauss_h0 (f := (cylSet w).indicator fun _ => 1)
        (measurable_const.indicator (measurableSet_cylSet hw)) zero_le_one
        (fun x _ => by by_cases hx : x ∈ cylSet w <;> simp [hx])
      have hL' : ∫ x in Ioo (0 : ℝ) 1, (cylSet w).indicator (fun _ => (1 : ℝ)) x = Z := by
        rw [setIntegral_indicator (measurableSet_cylSet hw),
          Set.inter_eq_right.mpr (cylSet_subset_Ioo hw), setIntegral_const, smul_eq_mul, mul_one]
        rfl
      have hR' : ∫ x, gaussInvDensity x * (cylSet w).indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure =
          ∫ x, (cylSet w).indicator gaussInvDensity x * 1 ∂gaussMeasure :=
        integral_congr_ae (Eventually.of_forall fun x => by
          by_cases hx : x ∈ cylSet w <;> simp [hx])
      linarith
    rw [hL, hR] at h1
    have hmap_Icc : ∀ y ∈ Icc (0 : ℝ) 1, cylMap w y ∈ Icc (0 : ℝ) 1 := fun y hy => by
      by_cases hn : w = []
      · subst hn; simpa [cylMap_nil] using hy
      have hb := cylTuple_bounds w hw
      rcases hct : cylTuple w with ⟨p, q, p', q'⟩
      rw [hct] at hb
      have hq : (0 : ℝ) < q := by exact_mod_cast hb.1
      have hpq : (p : ℝ) ≤ q := by exact_mod_cast hb.2.2.1
      have hp'q' : (p' : ℝ) ≤ q' := by exact_mod_cast (hb.2.2.2 hn).1
      have hden : 0 < (q : ℝ) + (q' : ℝ) * y := by nlinarith [hy.1]
      simp only [cylMap, hct]
      exact ⟨div_nonneg (by nlinarith [hy.1]) hden.le, (div_le_one hden).mpr (by nlinarith [hy.1])⟩
    refine ⟨fun y hy => div_pos (mul_pos (cylWeight_pos hw hy.1) (gaussInvDensity_pos (hmap_Icc y hy).1)) hZ,
      ((measurable_cylWeight w).mul (hgid_meas.comp (measurable_cylMap w))).div_const Z,
      by rw [integral_div, h1, div_self hZ.ne'],
      fun x hx y hy => ?_⟩
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hZ.le
    have hw_lip := cylWeight_log_lip hw hx hy
    have hh_lip := gaussInvDensity_log_lip (hmap_Icc x hx) (hmap_Icc y hy)
    have hmap_lip := cylMap_lip_one hw hx.1 hy.1
    have hh_lip2 : gaussInvDensity (cylMap w x) ≤ Real.exp |x - y| * gaussInvDensity (cylMap w y) :=
      hh_lip.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hmap_lip)
        (gaussInvDensity_pos (hmap_Icc y hy).1).le)
    calc cylWeight w x * gaussInvDensity (cylMap w x)
        ≤ (Real.exp |x - y| * cylWeight w y) * (Real.exp |x - y| * gaussInvDensity (cylMap w y)) :=
          mul_le_mul hw_lip hh_lip2 (gaussInvDensity_pos (hmap_Icc x hx).1).le
            (mul_nonneg (Real.exp_pos _).le (cylWeight_pos hw hy.1).le)
      _ = Real.exp (2 * |x - y|) * (cylWeight w y * gaussInvDensity (cylMap w y)) := by
          rw [show 2 * |x - y| = |x - y| + |x - y| by ring, Real.exp_add]; ring
  have psi_mixing_cyl_gauss {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {h : ℝ → ℝ} (hh : Measurable h)
      {N : ℝ} (hN : 0 ≤ N) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N) (m : ℕ) :
      |∫ x in cylSet w, h (gaussMap^[w.length + m] x) ∂gaussMeasure -
          (gaussMeasure (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure| ≤
        gaussMixC * gaussMixRho ^ m * (gaussMeasure (cylSet w)).toReal * ∫ x, |h x| ∂gaussMeasure := by
    set Z := (gaussMeasure (cylSet w)).toReal
    have hZ : 0 < Z := gaussMeasure_cylSet_pos hw
    have hrew : ∫ x in cylSet w, h (gaussMap^[w.length + m] x) ∂gaussMeasure =
        Z * ∫ y, (cylWeight w y / Z) * h (gaussMap^[m] y) ∂gaussMeasure := by
      rw [← integral_indicator (measurableSet_cylSet hw)]
      have h1 : ∫ x, (cylSet w).indicator (fun x => h (gaussMap^[w.length + m] x)) x ∂gaussMeasure =
          ∫ x, (cylSet w).indicator (fun _ => (1 : ℝ)) x * (h ∘ gaussMap^[m]) (gaussMap^[w.length] x) ∂gaussMeasure :=
        integral_congr_ae (Eventually.of_forall fun x => by
          by_cases hx : x ∈ cylSet w
          · simp only [Set.indicator_of_mem hx, one_mul, Function.comp_apply,
              ← Function.iterate_add_apply, Nat.add_comm m w.length]
          · simp [hx])
      rw [h1, ← transferOp_iter_duality (measurable_const.indicator (measurableSet_cylSet hw))
        (hh.comp (measurable_gaussMap.iterate m)) zero_le_one hN
        (fun x _ => by by_cases hx : x ∈ cylSet w <;> simp [hx])
        (fun x hx => by
          cases m with
          | zero => exact hhb x hx
          | succ k =>
              simp only [Function.comp_apply, Function.iterate_succ_apply']
              exact hhb _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) w.length]
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_Ioo_gaussMeasure] with y hy
      rw [transferOp_cyl_indicator hw _ hy, mul_one, Function.comp_apply]
      field_simp [hZ.ne']
    rw [hrew, show Z * (∫ y, (cylWeight w y / Z) * h (gaussMap^[m] y) ∂gaussMeasure) - Z * ∫ x, h x ∂gaussMeasure =
        Z * ((∫ y, (cylWeight w y / Z) * h (gaussMap^[m] y) ∂gaussMeasure) - ∫ x, h x ∂gaussMeasure) by ring,
      abs_mul, abs_of_pos hZ]
    have hp := psi_mixing_cone_func (cylDensity_gauss_mem_cone hw) hh hN hhb m
    calc Z * |(∫ y, (cylWeight w y / Z) * h (gaussMap^[m] y) ∂gaussMeasure) - ∫ x, h x ∂gaussMeasure|
        ≤ Z * (gaussMixC * gaussMixRho ^ m * ∫ x, |h x| ∂gaussMeasure) :=
          mul_le_mul_of_nonneg_left hp hZ.le
      _ = gaussMixC * gaussMixRho ^ m * Z * ∫ x, |h x| ∂gaussMeasure := by ring
  have psi_mixing_cyl_vol {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {h : ℝ → ℝ} (hh : Measurable h)
      {N : ℝ} (hN : 0 ≤ N) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N) (m : ℕ) :
      |(∫ x in cylSet w, h (gaussMap^[w.length + m] x)) -
          (volume (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure| ≤
        gaussMixC * gaussMixRho ^ m * (volume (cylSet w)).toReal * ∫ x, |h x| ∂gaussMeasure := by
    set Z := (volume (cylSet w)).toReal
    have hZ : 0 < Z := volume_cylSet_pos hw
    have hM : 0 ≤ 2 * Real.log 2 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    have hgid_meas : Measurable gaussInvDensity := by
      have : gaussInvDensity = fun x => Real.log 2 * (1 + x) := rfl; rw [this]; fun_prop
    have hrew : ∫ x in cylSet w, h (gaussMap^[w.length + m] x) =
        Z * ∫ y, (cylWeight w y * gaussInvDensity (cylMap w y) / Z) * h (gaussMap^[m] y) ∂gaussMeasure := by
      rw [← integral_indicator (measurableSet_cylSet hw)]
      have hsub : ∫ x, (cylSet w).indicator (fun x => h (gaussMap^[w.length + m] x)) x =
          ∫ x in Ioo (0 : ℝ) 1, (cylSet w).indicator (fun x => h (gaussMap^[w.length + m] x)) x := by
        rw [← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ cylSet w
        · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (cylSet_subset_Ioo hw hx)]
        · simp [Set.indicator, hx]
      rw [hsub, setIntegral_Ioo_eq_gauss_h0
        (f := (cylSet w).indicator (fun x => h (gaussMap^[w.length + m] x)))
        ((hh.comp (measurable_gaussMap.iterate (w.length + m))).indicator (measurableSet_cylSet hw)) hN
        (fun x hx => by
          by_cases hxm : x ∈ cylSet w
          · rw [Set.indicator_of_mem hxm]
            cases hlen : w.length + m with
            | zero => exact hhb x (Ioo_subset_Icc_self hx)
            | succ k =>
                rw [Function.iterate_succ_apply']
                exact hhb _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
          · simp [hxm, hN])]
      have h1 : ∫ x, gaussInvDensity x * (cylSet w).indicator (fun x => h (gaussMap^[w.length + m] x)) x ∂gaussMeasure =
          ∫ x, (cylSet w).indicator gaussInvDensity x * (h ∘ gaussMap^[m]) (gaussMap^[w.length] x) ∂gaussMeasure :=
        integral_congr_ae (Eventually.of_forall fun x => by
          by_cases hx : x ∈ cylSet w
          · simp only [Set.indicator_of_mem hx, Function.comp_apply,
              ← Function.iterate_add_apply, Nat.add_comm m w.length]
          · simp [hx])
      rw [h1, ← transferOp_iter_duality
        (hgid_meas.indicator (measurableSet_cylSet hw))
        (hh.comp (measurable_gaussMap.iterate m)) hM hN
        (fun x hx => by
          by_cases hxm : x ∈ cylSet w
          · rw [Set.indicator_of_mem hxm, abs_of_pos (gaussInvDensity_pos hx.1)]
            simp only [gaussInvDensity]; nlinarith [hx.2, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
          · simp [hxm, hM])
        (fun x hx => by
          cases m with
          | zero => exact hhb x hx
          | succ k =>
              simp only [Function.comp_apply, Function.iterate_succ_apply']
              exact hhb _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) w.length]
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_Ioo_gaussMeasure] with y hy
      rw [transferOp_cyl_indicator hw gaussInvDensity hy, Function.comp_apply]
      field_simp [hZ.ne']
    have hgoal := psi_mixing_cone_func (cylDensity_vol_mem_cone hw) hh hN hhb m
    have hrew' : ∫ x in cylSet w, h (gaussMap^[w.length + m] x) =
        Z * ∫ y, (cylWeight w y * gaussInvDensity (cylMap w y) / Z) * h (gaussMap^[m] y) ∂gaussMeasure := hrew
    calc |(∫ x in cylSet w, h (gaussMap^[w.length + m] x)) - Z * ∫ x, h x ∂gaussMeasure|
        = |Z * (∫ y, (cylWeight w y * gaussInvDensity (cylMap w y) / Z) * h (gaussMap^[m] y) ∂gaussMeasure) -
            Z * ∫ x, h x ∂gaussMeasure| := by
          have := congrArg (fun u : ℝ => u - Z * ∫ x, h x ∂gaussMeasure) hrew'
          exact congrArg abs this
      _ = Z * |(∫ y, (cylWeight w y * gaussInvDensity (cylMap w y) / Z) * h (gaussMap^[m] y) ∂gaussMeasure) -
            ∫ x, h x ∂gaussMeasure| := by rw [← mul_sub, abs_mul, abs_of_pos hZ]
      _ ≤ Z * (gaussMixC * gaussMixRho ^ m * ∫ x, |h x| ∂gaussMeasure) :=
          mul_le_mul_of_nonneg_left hgoal hZ.le
      _ = gaussMixC * gaussMixRho ^ m * Z * ∫ x, |h x| ∂gaussMeasure := by ring
  have vol_cyl_nonneg_bounds {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {h : ℝ → ℝ} (hh : Measurable h)
      {N : ℝ} (hN : 0 ≤ N) (hh0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, h x ≤ N)
      (m : ℕ) :
      Real.exp (-2) * (volume (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure ≤
          ∫ x in cylSet w, h (gaussMap^[w.length + m] x) ∧
        ∫ x in cylSet w, h (gaussMap^[w.length + m] x) ≤
          Real.exp 2 * (volume (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure := by
    set Z := (volume (cylSet w)).toReal
    have hZ : 0 < Z := volume_cylSet_pos hw
    have hg := cylDensity_vol_mem_cone hw
    have hM : 0 ≤ 2 * Real.log 2 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    have hgb : ∀ x ∈ Icc (0 : ℝ) 1,
        |(cylWeight w x * gaussInvDensity (cylMap w x) / Z)| ≤ Real.exp 2 := fun x hx => by
      rw [abs_of_pos (hg.1 x hx)]; exact (InCone2_bounds hg hx).2
    have hgid_meas : Measurable gaussInvDensity := by
      have : gaussInvDensity = fun x => Real.log 2 * (1 + x) := rfl; rw [this]; fun_prop
    have hrew : ∫ x in cylSet w, h (gaussMap^[w.length + m] x) =
        Z * ∫ y, transferOp^[m] (fun u => cylWeight w u * gaussInvDensity (cylMap w u) / Z) y * h y ∂gaussMeasure := by
      rw [transferOp_iter_duality hg.2.1 hh (Real.exp_pos 2).le hN hgb
        (fun x hx => by rw [abs_of_nonneg (hh0 x hx)]; exact hhb x hx) m]
      rw [← integral_indicator (measurableSet_cylSet hw)]
      have hsub : ∫ x, (cylSet w).indicator (fun x => h (gaussMap^[w.length + m] x)) x =
          ∫ x in Ioo (0 : ℝ) 1, (cylSet w).indicator (fun x => h (gaussMap^[w.length + m] x)) x := by
        rw [← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ cylSet w
        · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (cylSet_subset_Ioo hw hx)]
        · simp [Set.indicator, hx]
      rw [hsub, setIntegral_Ioo_eq_gauss_h0
        (f := (cylSet w).indicator (fun x => h (gaussMap^[w.length + m] x)))
        ((hh.comp (measurable_gaussMap.iterate (w.length + m))).indicator (measurableSet_cylSet hw)) hN
        (fun x hx => by
          by_cases hxm : x ∈ cylSet w
          · rw [Set.indicator_of_mem hxm]
            cases hlen : w.length + m with
            | zero =>
                simp only [Function.iterate_zero_apply]
                rw [abs_of_nonneg (hh0 x (Ioo_subset_Icc_self hx))]; exact hhb x (Ioo_subset_Icc_self hx)
            | succ k =>
                rw [Function.iterate_succ_apply']
                have hgm : gaussMap (gaussMap^[k] x) ∈ Icc (0 : ℝ) 1 :=
                  ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
                rw [abs_of_nonneg (hh0 _ hgm)]; exact hhb _ hgm
          · simp [hxm, hN])]
      have h1 : ∫ x, gaussInvDensity x * (cylSet w).indicator (fun x => h (gaussMap^[w.length + m] x)) x ∂gaussMeasure =
          ∫ x, (cylSet w).indicator gaussInvDensity x * (h ∘ gaussMap^[m]) (gaussMap^[w.length] x) ∂gaussMeasure :=
        integral_congr_ae (Eventually.of_forall fun x => by
          by_cases hx : x ∈ cylSet w
          · simp only [Set.indicator_of_mem hx, Function.comp_apply,
              ← Function.iterate_add_apply, Nat.add_comm m w.length]
          · simp [hx])
      rw [h1, ← transferOp_iter_duality
        (hgid_meas.indicator (measurableSet_cylSet hw))
        (hh.comp (measurable_gaussMap.iterate m)) hM hN
        (fun x hx => by
          by_cases hxm : x ∈ cylSet w
          · rw [Set.indicator_of_mem hxm, abs_of_pos (gaussInvDensity_pos hx.1)]
            simp only [gaussInvDensity]; nlinarith [hx.2, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
          · simp [hxm, hM])
        (fun x hx => by
          cases m with
          | zero => simp only [Function.comp_apply, Function.iterate_zero_apply]; rw [abs_of_nonneg (hh0 x hx)]; exact hhb x hx
          | succ k =>
              simp only [Function.comp_apply, Function.iterate_succ_apply']
              have hgm : gaussMap (gaussMap^[k] x) ∈ Icc (0 : ℝ) 1 :=
                ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
              rw [abs_of_nonneg (hh0 _ hgm)]; exact hhb _ hgm) w.length]
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_Ioo_gaussMeasure] with y hy
      rw [transferOp_cyl_indicator hw gaussInvDensity hy, Function.comp_apply]
      have hZeq : (volume (cylSet w)).toReal = Z := rfl
      rw [hZeq]; field_simp [hZ.ne']
    have hiter_bd : ∀ k : ℕ, ∀ y ∈ Icc (0 : ℝ) 1,
        Real.exp (-2) ≤ transferOp^[k] (fun u => cylWeight w u * gaussInvDensity (cylMap w u) / Z) y ∧
        transferOp^[k] (fun u => cylWeight w u * gaussInvDensity (cylMap w u) / Z) y ≤ Real.exp 2 := by
      intro k
      induction k with
      | zero => exact fun y hy => InCone2_bounds hg hy
      | succ k ih =>
          intro y hy
          rw [Function.iterate_succ_apply']
          have hsum_f := transferOp_summable_of_bounded (Real.exp_pos 2).le
            (fun z hz => by rw [abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) (ih z hz).1)]; exact (ih z hz).2) hy
          have hsum_w := (hasSum_cylWeight_singleton hy.1).summable
          constructor
          · calc Real.exp (-2) = (∑' d : ℕ, cylWeight [d + 1] y) * Real.exp (-2) := by
                  rw [(hasSum_cylWeight_singleton hy.1).tsum_eq, one_mul]
              _ = ∑' d : ℕ, cylWeight [d + 1] y * Real.exp (-2) := tsum_mul_right.symm
              _ ≤ transferOp (transferOp^[k] _) y := Summable.tsum_le_tsum (fun d =>
                  mul_le_mul_of_nonneg_left (ih _ (cylMap_singleton_mem_Icc d hy)).1
                    (cylWeight_pos (w := [d + 1]) (by simp) hy.1).le) (hsum_w.mul_right _) hsum_f
          · calc transferOp (transferOp^[k] _) y
                ≤ ∑' d : ℕ, cylWeight [d + 1] y * Real.exp 2 := Summable.tsum_le_tsum (fun d =>
                  mul_le_mul_of_nonneg_left (ih _ (cylMap_singleton_mem_Icc d hy)).2
                    (cylWeight_pos (w := [d + 1]) (by simp) hy.1).le) hsum_f (hsum_w.mul_right _)
              _ = Real.exp 2 := by rw [tsum_mul_right, (hasSum_cylWeight_singleton hy.1).tsum_eq, one_mul]
    have hint_h : Integrable h gaussMeasure := Integrable.of_bound hh.aestronglyMeasurable N (by
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hh0 x (Ioo_subset_Icc_self hx))]
      exact hhb x (Ioo_subset_Icc_self hx))
    have hint_Pmh : Integrable (fun y =>
        transferOp^[m] (fun u => cylWeight w u * gaussInvDensity (cylMap w u) / Z) y * h y) gaussMeasure :=
      Integrable.of_bound ((measurable_transferOp_iter hg.2.1 m).mul hh).aestronglyMeasurable
        (Real.exp 2 * N) (by
          filter_upwards [ae_mem_Ioo_gaussMeasure] with y hy
          have hyc := Ioo_subset_Icc_self hy
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh0 y hyc),
            abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) (hiter_bd m y hyc).1)]
          exact mul_le_mul (hiter_bd m y hyc).2 (hhb y hyc) (hh0 y hyc) (Real.exp_pos 2).le)
    rw [hrew]
    constructor
    · have hm := integral_mono_ae (hint_h.const_mul (Real.exp (-2))) hint_Pmh (by
        filter_upwards [ae_mem_Ioo_gaussMeasure] with y hy
        exact mul_le_mul_of_nonneg_right (hiter_bd m y (Ioo_subset_Icc_self hy)).1 (hh0 y (Ioo_subset_Icc_self hy)))
      rw [integral_const_mul] at hm
      nlinarith
    · have hm := integral_mono_ae hint_Pmh (hint_h.const_mul (Real.exp 2)) (by
        filter_upwards [ae_mem_Ioo_gaussMeasure] with y hy
        exact mul_le_mul_of_nonneg_right (hiter_bd m y (Ioo_subset_Icc_self hy)).2 (hh0 y (Ioo_subset_Icc_self hy)))
      rw [integral_const_mul] at hm
      nlinarith
  have volume_preimage_gaussMap_le {B : Set ℝ} (hB : MeasurableSet B) (j : ℕ) :
      (volume.restrict (Ioo (0 : ℝ) 1)).real (gaussMap^[j] ⁻¹' B) ≤
        Real.exp 2 * gaussMeasure.real B := by
    have h := (vol_cyl_nonneg_bounds (w := []) (by simp) (h := B.indicator fun _ => (1 : ℝ))
      (measurable_const.indicator hB) zero_le_one
      (fun x _ => by by_cases hx : x ∈ B <;> simp [hx])
      (fun x _ => by by_cases hx : x ∈ B <;> simp [hx]) j).2
    have hcyl : cylSet [] = Ioo (0 : ℝ) 1 := by simp [cylSet, cylMap_nil]
    rw [hcyl] at h
    have hL : ∫ x in Ioo (0 : ℝ) 1, B.indicator (fun _ => (1 : ℝ)) (gaussMap^[j] x) =
        (volume.restrict (Ioo (0 : ℝ) 1)).real (gaussMap^[j] ⁻¹' B) := by
      have : (fun x => B.indicator (fun _ => (1 : ℝ)) (gaussMap^[j] x)) =
          (gaussMap^[j] ⁻¹' B).indicator fun _ => (1 : ℝ) := by
        funext x; by_cases hx : gaussMap^[j] x ∈ B <;> simp [Set.indicator, hx]
      rw [this]
      simpa only [Pi.one_def] using integral_indicator_one (μ := volume.restrict (Ioo (0 : ℝ) 1))
        ((measurable_gaussMap.iterate j) hB)
    have hR : ∫ x, B.indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure = gaussMeasure.real B := by
      simpa only [Pi.one_def] using integral_indicator_one (μ := gaussMeasure) hB
    simp only [List.length_nil, zero_add, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_one, mul_one] at h
    rw [hL, hR] at h; exact h
  have gaussMeasure_digit_gt {L : ℝ} (hL : 1 ≤ L) :
      gaussMeasure.real {α ∈ Ioo (0 : ℝ) 1 | L < (cfDigit α 0 : ℝ)} ≤ 1 / (Real.log 2 * L) := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsub : {α ∈ Ioo (0 : ℝ) 1 | L < (cfDigit α 0 : ℝ)} ⊆ Ioo (0 : ℝ) (1 / L) := by
      rintro α ⟨⟨h0, _⟩, hgt⟩
      refine ⟨h0, ?_⟩
      have hfl : (cfDigit α 0 : ℝ) ≤ 1 / α := Nat.floor_le (by positivity)
      have : L < 1 / α := lt_of_lt_of_le hgt hfl
      have := (lt_div_iff₀ h0).mp this
      exact (lt_div_iff₀ (by linarith)).mpr (by linarith)
    have hle := gaussMeasure_le_volume (s := Ioo (0 : ℝ) (1 / L)) measurableSet_Ioo
    have hmono : gaussMeasure {α ∈ Ioo (0 : ℝ) 1 | L < (cfDigit α 0 : ℝ)} ≤
        gaussMeasure (Ioo (0 : ℝ) (1 / L)) := measure_mono hsub
    have hv : (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo (0 : ℝ) (1 / L)) ≤
        ENNReal.ofReal (1 / L) := by
      calc (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo (0 : ℝ) (1 / L))
          ≤ volume (Ioo (0 : ℝ) (1 / L)) := Measure.restrict_le_self _
        _ = ENNReal.ofReal (1 / L) := by rw [Real.volume_Ioo, sub_zero]
    have htot := hmono.trans (hle.trans (mul_le_mul_of_nonneg_left hv (by exact zero_le)))
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (Real.log 2)⁻¹)] at htot
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
    rw [ENNReal.toReal_ofReal (by positivity)] at hr
    refine hr.trans_eq ?_
    field_simp [hlog.ne', (show L ≠ 0 by linarith)]
  have volume_digit_gt (j : ℕ) {L : ℝ} (hL : 1 ≤ L) :
      (volume.restrict (Ioo (0 : ℝ) 1)).real {α | L < (cfDigit α j : ℝ)} ≤
        Real.exp 2 / (Real.log 2 * L) := by
    have hm : MeasurableSet {α : ℝ | L < (cfDigit α 0 : ℝ)} :=
      measurableSet_lt measurable_const
        ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
          (Nat.measurable_floor.comp (measurable_const.div measurable_id)))
    have hpre : {α : ℝ | L < (cfDigit α j : ℝ)} = gaussMap^[j] ⁻¹' {α | L < (cfDigit α 0 : ℝ)} := by
      ext α; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; dsimp only [cfDigit]; rw [show cfAlpha (gaussMap^[j] α) 0 = gaussMap^[j] α from rfl, gaussMap_iter_eq_cfAlpha]
    have h1 := volume_preimage_gaussMap_le hm j
    rw [← hpre] at h1
    have h2 : gaussMeasure.real {α | L < (cfDigit α 0 : ℝ)} =
        gaussMeasure.real {α ∈ Ioo (0 : ℝ) 1 | L < (cfDigit α 0 : ℝ)} := by
      refine measureReal_congr ?_
      filter_upwards [ae_mem_Ioo_gaussMeasure] with α hα
      exact propext ⟨fun h => ⟨hα, h⟩, fun h => h.2⟩
    rw [h2] at h1
    have h3 := gaussMeasure_digit_gt hL
    have he := Real.exp_pos 2
    calc (volume.restrict (Ioo (0 : ℝ) 1)).real {α | L < (cfDigit α j : ℝ)}
        ≤ Real.exp 2 * gaussMeasure.real {α ∈ Ioo (0 : ℝ) 1 | L < (cfDigit α 0 : ℝ)} := h1
      _ ≤ Real.exp 2 * (1 / (Real.log 2 * L)) := mul_le_mul_of_nonneg_left h3 he.le
      _ = Real.exp 2 / (Real.log 2 * L) := by ring
  have gaussMeasure_digit_eq_bounds (d : ℕ) (hd : 1 ≤ d) :
      (1 / (2 * Real.log 2 * ((d : ℝ) + 1) ^ 2) ≤ gaussMeasure.real {α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d}) ∧
        (gaussMeasure.real {α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d} ≤ 1 / (Real.log 2 * (d : ℝ) ^ 2)) := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hsub1 : cylSet [d] ⊆ {α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d} := by
      intro α hα
      refine ⟨cylSet_subset_Ioo (w := [d]) (by simp [hd]) hα, ?_⟩
      rcases hα with ⟨y, hy, rfl⟩
      exact (cylMap_singleton_eq_iff hd hy).2
    have hsub2 : {α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d} ⊆ Ioc (1 / ((d : ℝ) + 1)) (1 / (d : ℝ)) := by
      rintro α ⟨⟨h0, _⟩, hdig⟩
      have hfl : (d : ℝ) ≤ 1 / α ∧ 1 / α < (d : ℝ) + 1 :=
        (Nat.floor_eq_iff (by positivity : 0 ≤ 1 / α)).mp hdig
      constructor
      · rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ h0).mp hfl.2; linarith
      · rw [le_div_iff₀ (by positivity)]; have := (le_div_iff₀ h0).mp hfl.1; linarith
    have hvol_cyl : (volume (cylSet [d])).toReal = 1 / ((d : ℝ) * ((d : ℝ) + 1)) := by
      rw [volume_cylSet (w := [d]) (by simp [hd])]; simp only [cylTuple, mul_one, add_zero]
      push_cast; ring
    constructor
    · have hhd : ∀ a ∈ [d], 1 ≤ a := fun a ha => by simp only [List.mem_singleton] at ha; omega
      have hle := volume_restrict_Ioo_real_le_gauss (measurableSet_cylSet hhd)
      have hveq : (volume.restrict (Ioo (0 : ℝ) 1)).real (cylSet [d]) = (volume (cylSet [d])).toReal := by
        simp only [measureReal_def, Measure.restrict_apply (measurableSet_cylSet hhd),
          Set.inter_eq_left.mpr (cylSet_subset_Ioo hhd)]
      rw [hveq, hvol_cyl] at hle
      have hmono : gaussMeasure.real (cylSet [d]) ≤
          gaussMeasure.real {α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d} :=
        measureReal_mono hsub1 (measure_ne_top _ _)
      refine le_trans ?_ hmono
      have : 1 / (2 * Real.log 2 * ((d : ℝ) + 1) ^ 2) ≤
          (1 / ((d : ℝ) * ((d : ℝ) + 1))) / (2 * Real.log 2) := by
        rw [div_div]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hdiv : (1 / ((d : ℝ) * ((d : ℝ) + 1))) / (2 * Real.log 2) ≤ gaussMeasure.real (cylSet [d]) := by
        rw [div_le_iff₀ (by positivity)]; linarith
      exact this.trans hdiv
    · have hle := gaussMeasure_le_volume (s := Ioc (1 / ((d : ℝ) + 1)) (1 / (d : ℝ))) measurableSet_Ioc
      have hv : (volume.restrict (Ioo (0 : ℝ) 1)) (Ioc (1 / ((d : ℝ) + 1)) (1 / (d : ℝ))) ≤
          ENNReal.ofReal (1 / ((d : ℝ) * ((d : ℝ) + 1))) := by
        calc (volume.restrict (Ioo (0 : ℝ) 1)) (Ioc (1 / ((d : ℝ) + 1)) (1 / (d : ℝ)))
            ≤ volume (Ioc (1 / ((d : ℝ) + 1)) (1 / (d : ℝ))) := Measure.restrict_le_self _
          _ = ENNReal.ofReal (1 / (d : ℝ) - 1 / ((d : ℝ) + 1)) := by rw [Real.volume_Ioc]
          _ = ENNReal.ofReal (1 / ((d : ℝ) * ((d : ℝ) + 1))) := by
              congr 1; field_simp [(by positivity : (0 : ℝ) < d).ne', (by positivity : (0 : ℝ) < d + 1).ne']; ring
      have htot := (measure_mono hsub2).trans (hle.trans (mul_le_mul_of_nonneg_left hv (by exact zero_le)))
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (Real.log 2)⁻¹)] at htot
      have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
      rw [ENNReal.toReal_ofReal (by positivity)] at hr
      refine hr.trans ?_
      have h1 : (Real.log 2)⁻¹ * (1 / ((d : ℝ) * ((d : ℝ) + 1))) =
          1 / (Real.log 2 * ((d : ℝ) * ((d : ℝ) + 1))) := by
        field_simp [hlog.ne', (by positivity : (0 : ℝ) < d).ne', (by positivity : (0 : ℝ) < d + 1).ne']
      rw [h1]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have cyl_integral_change_var {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d)
      {F : ℝ → ℂ} :
      ‖∫ α in cylSet w, F α‖ =
        ‖∫ y in (0 : ℝ)..1,
          ((1 / (((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ) * y) ^ 2 : ℝ) : ℂ) *
            F (cylMap w y)‖ := by
    have hb := cylTuple_bounds w hw
    rcases hct : cylTuple w with ⟨p, q, p', q'⟩
    rw [hct] at hb
    have hq : (0 : ℝ) < q := by exact_mod_cast hb.1
    have hq' : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have hderiv : ∀ y ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (cylMap w) ((-1 : ℝ) ^ w.length / ((q : ℝ) + (q' : ℝ) * y) ^ 2) (Ioo 0 1) y := by
      intro y hy
      have hden : 0 < (q : ℝ) + (q' : ℝ) * y := by nlinarith [hy.1]
      have hnum_d : HasDerivAt (fun t => (p : ℝ) + (p' : ℝ) * t) (p' : ℝ) y := by
        simpa using ((hasDerivAt_id y).const_mul (p' : ℝ)).const_add (p : ℝ)
      have hden_d : HasDerivAt (fun t => (q : ℝ) + (q' : ℝ) * t) (q' : ℝ) y := by
        simpa using ((hasDerivAt_id y).const_mul (q' : ℝ)).const_add (q : ℝ)
      have hdet : (p : ℝ) * q' - (p' : ℝ) * q = (-1 : ℝ) ^ (w.length + 1) := by
        have := cylTuple_det w; rw [hct] at this; exact_mod_cast this
      have hpow : (-1 : ℝ) ^ (w.length + 1) = -((-1 : ℝ) ^ w.length) := by ring
      have hq_d : HasDerivAt (cylMap w) ((-1 : ℝ) ^ w.length / ((q : ℝ) + (q' : ℝ) * y) ^ 2) y := by
        have heq : cylMap w = fun t => ((p : ℝ) + (p' : ℝ) * t) / ((q : ℝ) + (q' : ℝ) * t) := by
          funext t; simp only [cylMap, hct]
        rw [heq]
        refine (hnum_d.div hden_d hden.ne').congr_deriv ?_
        rw [hpow] at hdet
        field_simp [hden.ne']; linarith
      exact hq_d.hasDerivWithinAt
    have hinj : Set.InjOn (cylMap w) (Ioo (0 : ℝ) 1) := (cylMap_injOn hw).mono fun _ hx => hx.1.le
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj F
    change ‖∫ α in cylMap w '' Ioo (0 : ℝ) 1, F α‖ = _
    rw [hchg, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    have hden : 0 < (q : ℝ) + (q' : ℝ) * y := by nlinarith [hy.1]
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (sq_pos_of_pos hden),
      Complex.real_smul]
  have cf_gold_osc_bound {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (_hne : w ≠ [])
      (n : ℕ) (S : Finset (ℕ × ℤ)) (hS : ∀ p ∈ S, p.1 < w.length)
      (Λ : ℤ)
      (hΛ : Λ = ∑ p ∈ S, (-1 : ℤ) ^ (p.1 + w.length) * p.2 *
        ((cylTuple (w.take p.1)).2.1 : ℤ))
      (hn : 0 < n) (hΛ_ne : Λ ≠ 0) :
      ‖∫ α in cylSet w,
          Complex.exp (2 * Real.pi * Complex.I *
            ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1))‖ ≤
        4 / ((n : ℝ) * |(Λ : ℝ)|) := by
    have hb := cylTuple_bounds w hw
    have hdet_w := cylTuple_det w
    rcases hct : cylTuple w with ⟨p, q, p', q'⟩
    rw [hct] at hb hdet_w
    have hq : (0 : ℝ) < q := by exact_mod_cast hb.1
    have hq'0 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have hq'q : (q' : ℝ) ≤ q := by exact_mod_cast hb.2.1
    set C : ℝ := (n : ℝ) * ∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
      (((cylTuple (w.take s.1)).2.1 : ℝ) * (p : ℝ) - ((cylTuple (w.take s.1)).1 : ℝ) * (q : ℝ))
    set D : ℝ := (n : ℝ) * ∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
      (((cylTuple (w.take s.1)).2.1 : ℝ) * (p' : ℝ) - ((cylTuple (w.take s.1)).1 : ℝ) * (q' : ℝ))
    have hΔ_eq : D * (q : ℝ) - C * (q' : ℝ) = (n : ℝ) * (Λ : ℝ) := by
      have hdet_r : (p' : ℝ) * (q : ℝ) - (p : ℝ) * (q' : ℝ) = (-1 : ℝ) ^ w.length := by
        have hr : (p : ℝ) * q' - (p' : ℝ) * q = (-1 : ℝ) ^ (w.length + 1) := by exact_mod_cast hdet_w
        have hp : (-1 : ℝ) ^ (w.length + 1) = -((-1 : ℝ) ^ w.length) := by ring
        linarith
      have hΛ_r : (Λ : ℝ) = ∑ s ∈ S, (-1 : ℝ) ^ (s.1 + w.length) * (s.2 : ℝ) *
          ((cylTuple (w.take s.1)).2.1 : ℝ) := by rw [hΛ]; push_cast; rfl
      rw [hΛ_r]
      dsimp only [C, D]
      have h1 : (n : ℝ) * (∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
            (((cylTuple (w.take s.1)).2.1 : ℝ) * p' - ((cylTuple (w.take s.1)).1 : ℝ) * q')) * q -
          (n : ℝ) * (∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
            (((cylTuple (w.take s.1)).2.1 : ℝ) * p - ((cylTuple (w.take s.1)).1 : ℝ) * q)) * q' =
          (n : ℝ) * ∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
            (((cylTuple (w.take s.1)).2.1 : ℝ) * ((p' : ℝ) * q - (p : ℝ) * q')) := by
        rw [mul_assoc, sum_mul, mul_assoc, sum_mul, ← mul_sub, ← sum_sub_distrib]
        congr 1; refine sum_congr rfl fun s _ => by ring
      rw [h1, hdet_r]
      congr 1; refine sum_congr rfl fun s _ => by rw [pow_add]; ring
    have hΔ_ne : D * (q : ℝ) - C * (q' : ℝ) ≠ 0 := by
      rw [hΔ_eq]; exact mul_ne_zero (by exact_mod_cast hn.ne') (by exact_mod_cast hΛ_ne)
    have hphase_ae : ∀ᵐ y ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        (n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta (cylMap w y) s.1 =
          (C + D * y) / ((q : ℝ) + (q' : ℝ) * y) := by
      have hq_null : ∀ᵐ y ∂(volume.restrict (Ioo (0 : ℝ) 1)), Irrational y := by
        rw [ae_iff]
        have : {x : ℝ | ¬Irrational x} = Set.range ((↑) : ℚ → ℝ) := by ext x; simp [Irrational]
        exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq
          (by rw [this]; exact (Set.countable_range _).measure_zero volume))
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hq_null] with y hy hyi
      have hαi := cylMap_irrational hw hy hyi
      have hαm := cylMap_mem_Ioo hw hy
      have hdig := (cylMap_cfAlpha_and_digits hw hy).2
      have hden : 0 < (q : ℝ) + (q' : ℝ) * y := by nlinarith [hy.1]
      have hterm : ∀ s ∈ S, convTheta (cylMap w y) s.1 =
          (-1 : ℝ) ^ s.1 * ((((cylTuple (w.take s.1)).2.1 : ℝ) * p -
            ((cylTuple (w.take s.1)).1 : ℝ) * q) +
            (((cylTuple (w.take s.1)).2.1 : ℝ) * p' -
            ((cylTuple (w.take s.1)).1 : ℝ) * q') * y) / ((q : ℝ) + (q' : ℝ) * y) := by
        intro s hs
        have hslt := hS s hs
        have htake : List.ofFn (fun i : Fin s.1 => cfDigit (cylMap w y) i.1) = w.take s.1 := by
          refine List.ext_get (by simp [hslt.le]) fun i h1 h2 => ?_
          have hi : i < w.length := by rw [List.length_ofFn] at h1; omega
          have hd := hdig ⟨i, hi⟩
          simp only [List.get_eq_getElem] at hd ⊢
          simpa [List.getElem_take] using hd
        have hpair := cylTuple_eq_convPair hαm.1 hαm.2 hαi s.1
        rw [htake] at hpair
        have hp_eq : (cylTuple (w.take s.1)).1 = convP (cylMap w y) s.1 := by rw [hpair]
        have hq_eq : (cylTuple (w.take s.1)).2.1 = convQ (cylMap w y) s.1 := by rw [hpair]
        have herr := conv_error hαm.1 hαm.2 hαi s.1
        have hsq : (-1 : ℝ) ^ s.1 * (-1 : ℝ) ^ s.1 = 1 := by rw [← mul_pow]; norm_num
        have hth : convTheta (cylMap w y) s.1 =
            (-1 : ℝ) ^ s.1 * ((convQ (cylMap w y) s.1 : ℝ) * cylMap w y - convP (cylMap w y) s.1) := by
          rw [herr, ← mul_assoc, hsq, one_mul]
        rw [hth, ← hp_eq, ← hq_eq]
        simp only [cylMap, hct]
        have hsub_eq : ((cylTuple (w.take s.1)).2.1 : ℝ) * (((p : ℝ) + (p' : ℝ) * y) / ((q : ℝ) + (q' : ℝ) * y)) -
            ((cylTuple (w.take s.1)).1 : ℝ) =
            ((((cylTuple (w.take s.1)).2.1 : ℝ) * (p : ℝ) - ((cylTuple (w.take s.1)).1 : ℝ) * (q : ℝ)) +
             (((cylTuple (w.take s.1)).2.1 : ℝ) * (p' : ℝ) - ((cylTuple (w.take s.1)).1 : ℝ) * (q' : ℝ)) * y) /
            ((q : ℝ) + (q' : ℝ) * y) := by
          have hden' : (q : ℝ) + (q' : ℝ) * y ≠ 0 := hden.ne'
          rw [mul_div_assoc', eq_div_iff hden', sub_mul]
          calc ((cylTuple (w.take s.1)).2.1 : ℝ) * ((p : ℝ) + (p' : ℝ) * y) / ((q : ℝ) + (q' : ℝ) * y) *
                ((q : ℝ) + (q' : ℝ) * y) - ((cylTuple (w.take s.1)).1 : ℝ) * ((q : ℝ) + (q' : ℝ) * y)
              = ((cylTuple (w.take s.1)).2.1 : ℝ) * ((p : ℝ) + (p' : ℝ) * y) -
                ((cylTuple (w.take s.1)).1 : ℝ) * ((q : ℝ) + (q' : ℝ) * y) := by
                  rw [div_mul_cancel₀ _ hden']
            _ = _ := by ring
        rw [hsub_eq]; ring
      calc (n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta (cylMap w y) s.1
          = (n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * ((-1 : ℝ) ^ s.1 *
              ((((cylTuple (w.take s.1)).2.1 : ℝ) * p - ((cylTuple (w.take s.1)).1 : ℝ) * q) +
               (((cylTuple (w.take s.1)).2.1 : ℝ) * p' - ((cylTuple (w.take s.1)).1 : ℝ) * q') * y) /
              ((q : ℝ) + (q' : ℝ) * y)) := by
            congr 1; exact sum_congr rfl fun s hs => by rw [hterm s hs]
        _ = (C + D * y) / ((q : ℝ) + (q' : ℝ) * y) := by
            dsimp only [C, D]
            have : ∑ s ∈ S, (s.2 : ℝ) * ((-1 : ℝ) ^ s.1 *
                ((((cylTuple (w.take s.1)).2.1 : ℝ) * p - ((cylTuple (w.take s.1)).1 : ℝ) * q) +
                 (((cylTuple (w.take s.1)).2.1 : ℝ) * p' - ((cylTuple (w.take s.1)).1 : ℝ) * q') * y) /
                ((q : ℝ) + (q' : ℝ) * y)) =
                (∑ s ∈ S, (s.2 : ℝ) * (-1 : ℝ) ^ s.1 *
                  ((((cylTuple (w.take s.1)).2.1 : ℝ) * p - ((cylTuple (w.take s.1)).1 : ℝ) * q) +
                   (((cylTuple (w.take s.1)).2.1 : ℝ) * p' - ((cylTuple (w.take s.1)).1 : ℝ) * q') * y)) /
                ((q : ℝ) + (q' : ℝ) * y) := by
              rw [sum_div]; exact sum_congr rfl fun _ _ => by ring
            rw [this, mul_div_assoc']
            congr 1; rw [mul_sum, mul_sum, mul_sum, sum_mul, ← sum_add_distrib]
            refine sum_congr rfl fun s _ => by ring
    have hchg := cyl_integral_change_var hw (F := fun α =>
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1)))
    rw [hchg, hct]
    have hae_int : ∫ y in (0 : ℝ)..1,
        ((1 / ((q : ℝ) + (q' : ℝ) * y) ^ 2 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta (cylMap w y) p.1)) =
        ∫ y in (0 : ℝ)..1,
          ((1 / ((q : ℝ) + (q' : ℝ) * y) ^ 2 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((C + D * y) / ((q : ℝ) + (q' : ℝ) * y))) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
        MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      refine integral_congr_ae ?_
      filter_upwards [hphase_ae] with y hy
      have hcy : ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta (cylMap w y) s.1 : ℂ) =
          ((C + D * y) / ((q : ℝ) + (q' : ℝ) * y) : ℂ) := by exact_mod_cast hy
      congr 2
      push_cast at hcy ⊢
      rw [hcy]
    rw [hae_int]
    have hibp := osc_cyl_ibp (a := 0) (b := 1) (q₁ := (q : ℝ)) (q₀ := (q' : ℝ)) (C := C) (D := D)
      (by norm_num) (by norm_num) (by norm_num) hq hq'0 hq'q hΔ_ne
    rw [hΔ_eq, abs_mul, abs_of_pos (by exact_mod_cast hn : (0 : ℝ) < n)] at hibp
    exact hibp
  have truncNegLog_bounds {L x : ℝ} (hL : 0 ≤ L) (hx : x ∈ Ioc (0 : ℝ) 1) :
      1 ≤ truncNegLog L x ∧ truncNegLog L x ≤ 1 + L := by
    have hnl : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)
    simp only [truncNegLog]
    exact ⟨by linarith [le_min hnl hL], by linarith [min_le_right (-Real.log x) L]⟩
  have truncNegLog_log_lip {L : ℝ} (hL : 0 ≤ L) (d : ℕ) {x y : ℝ}
      (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
      truncNegLog L (cylMap [d + 1] x) ≤ Real.exp |x - y| * truncNegLog L (cylMap [d + 1] y) := by
    have hd1 : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
    have hdx : 0 < ((d + 1 : ℕ) : ℝ) + x := by linarith [hx.1]
    have hdy : 0 < ((d + 1 : ℕ) : ℝ) + y := by linarith [hy.1]
    have hnx : -Real.log (cylMap [d + 1] x) = Real.log (((d + 1 : ℕ) : ℝ) + x) := by
      rw [cylMap_singleton, one_div, Real.log_inv, neg_neg]
    have hny : -Real.log (cylMap [d + 1] y) = Real.log (((d + 1 : ℕ) : ℝ) + y) := by
      rw [cylMap_singleton, one_div, Real.log_inv, neg_neg]
    simp only [truncNegLog, hnx, hny]
    have hly_nn : 0 ≤ Real.log (((d + 1 : ℕ) : ℝ) + y) := Real.log_nonneg (by linarith [hy.1])
    have hmin_nn : 0 ≤ min (Real.log (((d + 1 : ℕ) : ℝ) + y)) L := le_min hly_nn hL
    by_cases hxy : x ≤ y
    · have hml : min (Real.log (((d + 1 : ℕ) : ℝ) + x)) L ≤ min (Real.log (((d + 1 : ℕ) : ℝ) + y)) L :=
        min_le_min_right L (Real.log_le_log hdx (by linarith))
      calc 1 + min (Real.log (((d + 1 : ℕ) : ℝ) + x)) L
          ≤ 1 + min (Real.log (((d + 1 : ℕ) : ℝ) + y)) L := by linarith
        _ ≤ Real.exp |x - y| * (1 + min (Real.log (((d + 1 : ℕ) : ℝ) + y)) L) :=
            le_mul_of_one_le_left (by linarith) (Real.one_le_exp (abs_nonneg _))
    · push Not at hxy
      have hlog_diff : Real.log (((d + 1 : ℕ) : ℝ) + x) - Real.log (((d + 1 : ℕ) : ℝ) + y) ≤ x - y := by
        rw [← Real.log_div hdx.ne' hdy.ne']
        calc Real.log ((((d + 1 : ℕ) : ℝ) + x) / (((d + 1 : ℕ) : ℝ) + y))
            ≤ ((((d + 1 : ℕ) : ℝ) + x) / (((d + 1 : ℕ) : ℝ) + y)) - 1 :=
              Real.log_le_sub_one_of_pos (div_pos hdx hdy)
          _ = (x - y) / (((d + 1 : ℕ) : ℝ) + y) := by field_simp [hdy.ne']; ring
          _ ≤ (x - y) / 1 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith [hy.1])
          _ = x - y := div_one _
      have hml : min (Real.log (((d + 1 : ℕ) : ℝ) + x)) L ≤ min (Real.log (((d + 1 : ℕ) : ℝ) + y)) L + (x - y) := by
        by_cases hc : Real.log (((d + 1 : ℕ) : ℝ) + y) ≤ L
        · rw [min_eq_left hc]; exact (min_le_left _ _).trans (by linarith)
        · push Not at hc; rw [min_eq_right hc.le]; exact (min_le_right _ _).trans (by linarith)
      have hdiff_le : x - y ≤ |x - y| := le_abs_self _
      calc 1 + min (Real.log (((d + 1 : ℕ) : ℝ) + x)) L
          ≤ (1 + min (Real.log (((d + 1 : ℕ) : ℝ) + y)) L) + |x - y| := by linarith
        _ ≤ (1 + |x - y|) * (1 + min (Real.log (((d + 1 : ℕ) : ℝ) + y)) L) := by nlinarith
        _ ≤ Real.exp |x - y| * (1 + min (Real.log (((d + 1 : ℕ) : ℝ) + y)) L) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp |x - y|]) (by linarith)
  have transferOp_truncNegLog_mem_cone {L : ℝ} (hL : 0 ≤ L) :
      InCone2 (fun x => transferOp (truncNegLog L) x / ∫ y, truncNegLog L y ∂gaussMeasure) := by
    set μ := ∫ y, truncNegLog L y ∂gaussMeasure
    have hm_f : Measurable (truncNegLog L) :=
      measurable_const.add (Real.measurable_log.neg.min measurable_const)
    have hint_f : Integrable (truncNegLog L) gaussMeasure :=
      Integrable.of_bound hm_f.aestronglyMeasurable (1 + L) (by
        filter_upwards [ae_mem_Ioo_gaussMeasure] with y hy
        have ⟨h1, h2⟩ := truncNegLog_bounds hL ⟨hy.1, hy.2.le⟩
        rw [Real.norm_eq_abs, abs_of_pos (by linarith)]; exact h2)
    have hμ_ge : 1 ≤ μ := by
      calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂gaussMeasure := by simp
        _ ≤ ∫ y, truncNegLog L y ∂gaussMeasure := integral_mono_ae (integrable_const _) hint_f (by
            filter_upwards [ae_mem_Ioo_gaussMeasure] with y hy
            exact (truncNegLog_bounds hL ⟨hy.1, hy.2.le⟩).1)
    have hμ_pos : 0 < μ := by linarith
    have hP_ge : ∀ x ∈ Icc (0 : ℝ) 1, 1 ≤ transferOp (truncNegLog L) x := fun x hx => by
      have hsum := transferOp_summable_of_bounded (g := truncNegLog L) (M := 1 + L) (by linarith)
        (fun y hy => by
          by_cases hy0 : y = 0
          · subst hy0
            have h0 : truncNegLog L 0 = 1 := by simp [truncNegLog, min_eq_left hL]
            rw [h0, abs_one]; linarith
          · have ⟨h1, h2⟩ := truncNegLog_bounds hL ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), hy.2⟩
            rw [abs_of_pos (by linarith)]; exact h2) hx
      calc (1 : ℝ) = ∑' d : ℕ, cylWeight [d + 1] x * 1 := by
            rw [tsum_mul_right, (hasSum_cylWeight_singleton hx.1).tsum_eq, one_mul]
        _ ≤ transferOp (truncNegLog L) x := Summable.tsum_le_tsum (fun d => by
            have hm := cylMap_singleton_mem_Icc d hx
            have hpos : 0 < cylMap [d + 1] x := by
              rw [cylMap_singleton]; have : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
              exact one_div_pos.mpr (by linarith [hx.1])
            exact mul_le_mul_of_nonneg_left (truncNegLog_bounds hL ⟨hpos, hm.2⟩).1
              (cylWeight_pos (w := [d + 1]) (by simp) hx.1).le)
            ((hasSum_cylWeight_singleton hx.1).summable.mul_right 1) hsum
    have hP_int : ∫ x, transferOp (truncNegLog L) x ∂gaussMeasure = μ :=
      transferOp_integral_nonneg hm_f
        (fun y hy => by
          by_cases hy0 : y = 0
          · subst hy0; simp [truncNegLog, min_eq_left hL]
          · linarith [(truncNegLog_bounds hL ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), hy.2⟩).1])
        ⟨1 + L, by linarith, fun y hy => by
          by_cases hy0 : y = 0
          · subst hy0; simp [truncNegLog, min_eq_left hL]; linarith
          · exact (truncNegLog_bounds hL ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), hy.2⟩).2⟩
    refine ⟨fun x hx => div_pos (by linarith [hP_ge x hx]) hμ_pos,
      (measurable_transferOp hm_f).div_const μ,
      by rw [integral_div, hP_int, div_self hμ_pos.ne'],
      fun x hx y hy => ?_⟩
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hμ_pos.le
    have hfb : ∀ z ∈ Icc (0 : ℝ) 1, |truncNegLog L z| ≤ 1 + L := fun z hz => by
      by_cases hz0 : z = 0
      · subst hz0; simp only [truncNegLog, Real.log_zero, neg_zero, min_eq_left hL, add_zero, abs_one]; linarith
      · have ⟨h1, h2⟩ := truncNegLog_bounds hL ⟨lt_of_le_of_ne hz.1 (Ne.symm hz0), hz.2⟩
        rw [abs_of_pos (by linarith)]; exact h2
    have hsx := transferOp_summable_of_bounded (by linarith) hfb hx
    have hsy := transferOp_summable_of_bounded (by linarith) hfb hy
    dsimp only [transferOp]; rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun d => ?_) hsx (hsy.mul_left _)
    have hw := cylWeight_log_lip (w := [d + 1]) (by simp) hx hy
    have hf := truncNegLog_log_lip hL d hx hy
    have hfy_nn : 0 ≤ truncNegLog L (cylMap [d + 1] y) := by
      have hm := cylMap_singleton_mem_Icc d hy
      have hpos : 0 < cylMap [d + 1] y := by
        rw [cylMap_singleton]; have : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
        exact one_div_pos.mpr (by linarith [hy.1])
      linarith [(truncNegLog_bounds hL ⟨hpos, hm.2⟩).1]
    have hfx_nn : 0 ≤ truncNegLog L (cylMap [d + 1] x) := by
      have hm := cylMap_singleton_mem_Icc d hx
      have hpos : 0 < cylMap [d + 1] x := by
        rw [cylMap_singleton]; have : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
        exact one_div_pos.mpr (by linarith [hx.1])
      linarith [(truncNegLog_bounds hL ⟨hpos, hm.2⟩).1]
    calc cylWeight [d + 1] x * truncNegLog L (cylMap [d + 1] x)
        ≤ (Real.exp |x - y| * cylWeight [d + 1] y) *
            (Real.exp |x - y| * truncNegLog L (cylMap [d + 1] y)) :=
          mul_le_mul hw hf hfx_nn (mul_nonneg (Real.exp_pos _).le (cylWeight_pos (w := [d + 1]) (by simp) hy.1).le)
      _ = Real.exp (2 * |x - y|) * (cylWeight [d + 1] y * truncNegLog L (cylMap [d + 1] y)) := by
          rw [show 2 * |x - y| = |x - y| + |x - y| by ring, Real.exp_add]; ring
  have integral_neg_log_gaussMeasure :
      ∫ x, (-Real.log x) ∂gaussMeasure = Real.pi ^ 2 / (12 * Real.log 2) := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [gaussMeasure]
    change ∫ x, (-Real.log x) ∂((volume.restrict (Ioo (0 : ℝ) 1)).withDensity (ENNReal.ofReal ∘ gaussDensity)) = _
    rw [integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp (by
        have : gaussDensity = fun x => (Real.log 2)⁻¹ * (1 + x)⁻¹ := rfl
        rw [this]; fun_prop))
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have h_ae : ∫ x in Ioo (0 : ℝ) 1, (ENNReal.ofReal (gaussDensity x)).toReal • (-Real.log x) =
        (Real.log 2)⁻¹ * ∫ x in Ioc (0 : ℝ) 1, (-Real.log x) / (1 + x) := by
      rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      rw [smul_eq_mul, ENNReal.toReal_ofReal (gaussDensity_pos hx.1.le).le]
      simp only [gaussDensity]; ring
    have h_ae' : ∫ x in Ioo (0 : ℝ) 1, ((ENNReal.ofReal ∘ gaussDensity) x).toReal • (-Real.log x) =
        (Real.log 2)⁻¹ * ∫ x in Ioc (0 : ℝ) 1, (-Real.log x) / (1 + x) := by
      simpa only [Function.comp_apply] using h_ae
    rw [h_ae', integral_neg_log_div_one_add]
    field_simp [hlog.ne']
  have integrable_neg_log_gaussMeasure : Integrable (fun x => -Real.log x) gaussMeasure := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbase : IntegrableOn (fun x => (-Real.log x) / (1 + x)) (Ioc (0 : ℝ) 1) volume := by
      refine integrableOn_neg_log_Ioc.mono'
        ((Real.measurable_log.neg.div (measurable_const.add measurable_id)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hnn : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn (by linarith [hx.1]))]
      exact div_le_self hnn (by linarith [hx.1])
    have hrew : gaussMeasure = (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun x => ((gaussDensity x).toNNReal : ℝ≥0∞)) := by
      dsimp only [gaussMeasure]; congr 1
    rw [hrew, integrable_withDensity_iff_integrable_smul₀ (by
      have : gaussDensity = fun x => (Real.log 2)⁻¹ * (1 + x)⁻¹ := rfl
      exact (by rw [this]; fun_prop : Measurable gaussDensity).real_toNNReal.aemeasurable)]
    have hconst : IntegrableOn (fun x => (Real.log 2)⁻¹ * ((-Real.log x) / (1 + x))) (Ioo (0 : ℝ) 1) volume :=
      IntegrableOn.mono_set (hbase.const_mul (Real.log 2)⁻¹) Ioo_subset_Ioc_self
    refine hconst.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (gaussDensity_pos hx.1.le).le]
    simp only [gaussDensity]; ring
  have log_convQ_approx {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (r : ℕ) :
      |Real.log (convQ α (r + 1) : ℝ) - ∑ j ∈ range (r + 1), (-Real.log (cfAlpha α j))| ≤
        Real.log 2 := by
    have hprod : convTheta α r = ∏ j ∈ range (r + 1), cfAlpha α j := by
      induction r with
      | zero => simp [convTheta, cfAlpha]
      | succ k ih =>
          rw [show convTheta α (k + 1) = cfAlpha α (k + 1) * convTheta α k from rfl, ih, mul_comm, ← prod_range_succ (fun j => cfAlpha α j) (k + 1)]
    have hlog_th : -Real.log (convTheta α r) = ∑ j ∈ range (r + 1), (-Real.log (cfAlpha α j)) := by
      rw [hprod, Real.log_prod (fun j _ => (cfAlpha_irrational hα0 hα1 hirr j).1.ne'), ← sum_neg_distrib]
    rw [← hlog_th]
    have hth_pos := convTheta_pos hα0 hα1 hirr r
    have hq_pos : (0 : ℝ) < convQ α r := by exact_mod_cast convQ_pos hα0 hα1 hirr r
    have hq1_pos : (0 : ℝ) < convQ α (r + 1) := by exact_mod_cast convQ_pos hα0 hα1 hirr (r + 1)
    have hq_le : (convQ α r : ℝ) ≤ convQ α (r + 1) := by exact_mod_cast convQ_mono hα0 hα1 hirr r
    have hth1_pos := convTheta_pos hα0 hα1 hirr (r + 1)
    have hth1_lt : convTheta α (r + 1) < convTheta α r := by
      have := convTheta_lt_prev hα0 hα1 hirr (r + 1); simpa [convThetaPrev] using this
    have hid := conv_theta_q_id hα0 hα1 hirr (r + 1)
    simp only [convThetaPrev, convQPrev] at hid
    have hhi : (convQ α (r + 1) : ℝ) * convTheta α r < 1 := by
      have : 0 < (convQ α r : ℝ) * convTheta α (r + 1) := mul_pos hq_pos hth1_pos
      linarith
    have hlo : (1 / 2 : ℝ) < (convQ α (r + 1) : ℝ) * convTheta α r := by
      have hlt2 : (convQ α r : ℝ) * convTheta α (r + 1) < (convQ α r : ℝ) * convTheta α r :=
        mul_lt_mul_of_pos_left hth1_lt hq_pos
      have hle3 : (convQ α r : ℝ) * convTheta α r ≤ (convQ α (r + 1) : ℝ) * convTheta α r :=
        mul_le_mul_of_nonneg_right hq_le hth_pos.le
      linarith
    rw [show Real.log (convQ α (r + 1) : ℝ) - (-Real.log (convTheta α r)) =
        Real.log ((convQ α (r + 1) : ℝ) * convTheta α r) by rw [Real.log_mul hq1_pos.ne' hth_pos.ne']; ring]
    rw [abs_le]
    constructor
    · calc -Real.log 2 = Real.log (1 / 2 : ℝ) := by rw [one_div, Real.log_inv]
        _ ≤ Real.log ((convQ α (r + 1) : ℝ) * convTheta α r) := Real.log_le_log (by norm_num) hlo.le
    · exact (Real.log_le_log (mul_pos hq1_pos hth_pos) hhi.le).trans_eq (by simp) |>.trans (Real.log_nonneg (by norm_num))
  have truncNegLog_iter_bounds {L : ℝ} (hL : 0 ≤ L) (i : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
      1 ≤ truncNegLog L (gaussMap^[i] x) ∧ truncNegLog L (gaussMap^[i] x) ≤ 1 + L := by
    cases i with
    | zero => exact truncNegLog_bounds hL ⟨hx.1, hx.2.le⟩
    | succ t =>
        rw [Function.iterate_succ_apply']
        by_cases h0 : gaussMap (gaussMap^[t] x) = 0
        · rw [h0]; dsimp only [truncNegLog]; rw [Real.log_zero, neg_zero, min_eq_left hL, add_zero]
          exact ⟨le_rfl, by linarith⟩
        · exact truncNegLog_bounds hL
            ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h0), (Int.fract_lt_one _).le⟩

  have khinchin_levy {ε : ℝ} (hε : 0 < ε) :
      Tendsto
        (fun r : ℕ => (volume.restrict (Ioo (0 : ℝ) 1)).real
          {α | ε < |(1 / (r : ℝ)) * Real.log (convQ α r : ℝ) - Real.pi ^ 2 / (12 * Real.log 2)|})
        atTop (𝓝 0) := by
    set cKL := Real.pi ^ 2 / (12 * Real.log 2)
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set δ' : ℝ := δ / (2 * Real.log 2)
    have hδ' : 0 < δ' := by positivity
    have htend_tail : Tendsto
        (fun L : ℕ => ∫ x, ((-Real.log x) - min (-Real.log x) (L : ℝ)) ∂gaussMeasure)
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂gaussMeasure := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun x => |-Real.log x|)
        (fun L => (Real.measurable_log.neg.sub (Real.measurable_log.neg.min measurable_const)).aestronglyMeasurable)
        integrable_neg_log_gaussMeasure.abs
        (fun L => by
          filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
          have hnn : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _)), abs_of_nonneg hnn]
          linarith [le_min hnn (Nat.cast_nonneg (α := ℝ) L)])
        (by
          filter_upwards [ae_mem_Ioo_gaussMeasure] with x _
          obtain ⟨L0, hL0⟩ := exists_nat_ge (-Real.log x)
          refine tendsto_atTop_of_eventually_const (i₀ := L0) fun L hL => ?_
          have hle : -Real.log x ≤ (L : ℝ) := hL0.trans (by exact_mod_cast hL)
          simp [min_eq_left hle])
    obtain ⟨L, hL_tail⟩ := (Metric.tendsto_atTop.mp htend_tail) (min (ε / 8) (δ' * ε / 12))
      (lt_min (by linarith) (by positivity))
    have hL_nn : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    have htail_val : 0 ≤ ∫ x, ((-Real.log x) - min (-Real.log x) (L : ℝ)) ∂gaussMeasure ∧
        ∫ x, ((-Real.log x) - min (-Real.log x) (L : ℝ)) ∂gaussMeasure < min (ε / 8) (δ' * ε / 12) := by
      constructor
      · exact integral_nonneg_of_ae (Eventually.of_forall fun x => sub_nonneg.mpr (min_le_left _ _))
      · have h := hL_tail L le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg
          (integral_nonneg_of_ae (Eventually.of_forall fun x => sub_nonneg.mpr (min_le_left _ _)))] at h
        exact h
    set f := truncNegLog (L : ℝ)
    set μf := ∫ x, f x ∂gaussMeasure
    have hm_f : Measurable f := measurable_const.add (Real.measurable_log.neg.min measurable_const)
    have hf_b : ∀ x ∈ Ioo (0 : ℝ) 1, 1 ≤ f x ∧ f x ≤ 1 + (L : ℝ) :=
      fun x hx => truncNegLog_bounds hL_nn ⟨hx.1, hx.2.le⟩
    have hint_f : Integrable f gaussMeasure := Integrable.of_bound hm_f.aestronglyMeasurable (1 + L) (by
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (by linarith [(hf_b x hx).1])]; exact (hf_b x hx).2)
    have hμf_ge : 1 ≤ μf := by
      calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂gaussMeasure := by simp
        _ ≤ ∫ x, f x ∂gaussMeasure := integral_mono_ae (integrable_const _) hint_f
            (by filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; exact (hf_b x hx).1)
    have hμf_le : μf ≤ 1 + L := by
      calc μf ≤ ∫ _, (1 + (L : ℝ)) ∂gaussMeasure := integral_mono_ae hint_f (integrable_const _)
            (by filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; exact (hf_b x hx).2)
        _ = 1 + L := by simp
    have hμf_diff : (1 + cKL) - μf = ∫ x, ((-Real.log x) - min (-Real.log x) (L : ℝ)) ∂gaussMeasure := by
      have h1 : 1 + cKL = ∫ x, (1 + (-Real.log x)) ∂gaussMeasure := by
        rw [integral_add (integrable_const _) integrable_neg_log_gaussMeasure,
          integral_neg_log_gaussMeasure]; simp [cKL]
      rw [h1, ← integral_sub (f := fun x => 1 + -Real.log x) (g := f)
        ((integrable_const _).add integrable_neg_log_gaussMeasure) hint_f]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp [f, truncNegLog])
    have hcov : ∀ m : ℕ, 1 ≤ m →
        |∫ x, (f x - μf) * (f (gaussMap^[m] x) - μf) ∂gaussMeasure| ≤
          gaussMixC * gaussMixRho ^ (m - 1) * (1 + L) ^ 2 := by
      intro m hm
      have hcone := transferOp_truncNegLog_mem_cone hL_nn
      have hμf_pos : 0 < μf := by linarith
      have hfb_Icc : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ 1 + L := fun x hx => by
        by_cases hx0 : x = 0
        · subst hx0; simp only [f, truncNegLog, Real.log_zero, neg_zero, min_eq_left hL_nn, add_zero, abs_one]; exact by linarith
        · have ⟨h1, h2⟩ := truncNegLog_bounds hL_nn ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩
          rw [abs_of_pos (by linarith)]; exact h2
      have hrew : ∫ x, f x * f (gaussMap^[m] x) ∂gaussMeasure =
          μf * ∫ y, (transferOp f y / μf) * f (gaussMap^[m - 1] y) ∂gaussMeasure := by
        have h1 : ∫ x, f x * f (gaussMap^[m] x) ∂gaussMeasure =
            ∫ x, f x * (f ∘ gaussMap^[m - 1]) (gaussMap x) ∂gaussMeasure := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [Function.comp_apply, ← Function.iterate_succ_apply, show (m - 1).succ = m by omega]
        rw [h1, ← transferOp_duality_real (M := 1 + L) (N := 1 + L) hm_f
          (hm_f.comp (measurable_gaussMap.iterate (m - 1)))
          (by linarith) (by linarith) hfb_Icc
          (fun x hx => by
            cases h : m - 1 with
            | zero => exact hfb_Icc x hx
            | succ k =>
                simp only [Function.comp_apply, Function.iterate_succ_apply']
                exact hfb_Icc _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)]
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun y => by
          simp only [Function.comp_apply]; field_simp [hμf_pos.ne'])
      have hcenter : ∫ x, (f x - μf) * (f (gaussMap^[m] x) - μf) ∂gaussMeasure =
          (∫ x, f x * f (gaussMap^[m] x) ∂gaussMeasure) - μf ^ 2 := by
        have hmp := gaussMap_measurePreserving.iterate m
        have hint_fm : Integrable (fun x => f (gaussMap^[m] x)) gaussMeasure :=
          Integrable.of_bound (hm_f.comp (measurable_gaussMap.iterate m)).aestronglyMeasurable (1 + L) (by filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; rw [Real.norm_eq_abs]; exact hfb_Icc _ (by cases m with | zero => exact Ioo_subset_Icc_self hx | succ k => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩))
        have hint_ffm : Integrable (fun x => f x * f (gaussMap^[m] x)) gaussMeasure :=
          Integrable.of_bound (hm_f.mul (hm_f.comp (measurable_gaussMap.iterate m))).aestronglyMeasurable
            ((1 + L) ^ 2) (by
              filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
              rw [Real.norm_eq_abs, abs_mul, sq]
              have hgm : gaussMap^[m] x ∈ Icc (0 : ℝ) 1 := by
                cases m with
                | zero => exact Ioo_subset_Icc_self hx
                | succ k => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
              exact mul_le_mul (hfb_Icc x (Ioo_subset_Icc_self hx))
                (hfb_Icc _ hgm) (abs_nonneg _) (by linarith))
        have hmean_m : ∫ x, f (gaussMap^[m] x) ∂gaussMeasure = μf := by
          rw [← integral_map (measurable_gaussMap.iterate m).aemeasurable hm_f.aestronglyMeasurable,
            hmp.map_eq]
        have hexp : (fun x => (f x - μf) * (f (gaussMap^[m] x) - μf)) =
            fun x => f x * f (gaussMap^[m] x) - μf * f (gaussMap^[m] x) - μf * f x + μf ^ 2 :=
          funext fun _ => by ring
        rw [hexp,
          integral_add (f := fun x => f x * f (gaussMap^[m] x) - μf * f (gaussMap^[m] x) - μf * f x)
            (g := fun _ => μf ^ 2) ((hint_ffm.sub (hint_fm.const_mul μf)).sub (hint_f.const_mul μf)) (integrable_const _),
          integral_sub (f := fun x => f x * f (gaussMap^[m] x) - μf * f (gaussMap^[m] x))
            (g := fun x => μf * f x) (hint_ffm.sub (hint_fm.const_mul μf)) (hint_f.const_mul μf),
          integral_sub (f := fun x => f x * f (gaussMap^[m] x))
            (g := fun x => μf * f (gaussMap^[m] x)) hint_ffm (hint_fm.const_mul μf),
          integral_const_mul, integral_const_mul, integral_const, hmean_m]
        simp; ring
      rw [hcenter, hrew, show μf * (∫ y, (transferOp f y / μf) * f (gaussMap^[m - 1] y) ∂gaussMeasure) - μf ^ 2 =
          μf * ((∫ y, (transferOp f y / μf) * f (gaussMap^[m - 1] y) ∂gaussMeasure) - ∫ x, f x ∂gaussMeasure) by ring,
        abs_mul, abs_of_pos hμf_pos]
      have hp := psi_mixing_cone_func hcone hm_f (by linarith) hfb_Icc (m - 1)
      have hμf_le : μf ≤ 1 + L := by
        calc μf ≤ ∫ _, (1 + (L : ℝ)) ∂gaussMeasure := integral_mono_ae hint_f (integrable_const _) (by
              filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; exact (hf_b x hx).2)
          _ = 1 + L := by simp
      have hfabs_le : ∫ x, |f x| ∂gaussMeasure ≤ 1 + L := by
        calc ∫ x, |f x| ∂gaussMeasure ≤ ∫ _, (1 + (L : ℝ)) ∂gaussMeasure :=
              integral_mono_ae hint_f.abs (integrable_const _) (by
                filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; exact hfb_Icc x (Ioo_subset_Icc_self hx))
          _ = 1 + L := by simp
      calc μf * |(∫ y, (transferOp f y / μf) * f (gaussMap^[m - 1] y) ∂gaussMeasure) - ∫ x, f x ∂gaussMeasure|
          ≤ μf * (gaussMixC * gaussMixRho ^ (m - 1) * ∫ x, |f x| ∂gaussMeasure) :=
            mul_le_mul_of_nonneg_left hp hμf_pos.le
        _ ≤ (1 + L) * (gaussMixC * gaussMixRho ^ (m - 1) * (1 + L)) :=
            mul_le_mul hμf_le (mul_le_mul_of_nonneg_left hfabs_le
              (mul_nonneg gaussMixC_pos.le (pow_nonneg gaussMixRho_pos.le _)))
              (mul_nonneg (mul_nonneg gaussMixC_pos.le (pow_nonneg gaussMixRho_pos.le _))
                (integral_nonneg fun _ => abs_nonneg _)) (by linarith)
        _ = gaussMixC * gaussMixRho ^ (m - 1) * (1 + L) ^ 2 := by ring
    set Cvar : ℝ := (1 + L) ^ 2 * (1 + 2 * gaussMixC / (1 - gaussMixRho))
    have hCvar_nn : 0 ≤ Cvar :=
      mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one
        (div_nonneg (by linarith [gaussMixC_pos]) (by linarith [gaussMixRho_lt_one])))
    have hvar : ∀ r : ℕ, ∫ x, (∑ j ∈ range r, (f (gaussMap^[j] x) - μf)) ^ 2 ∂gaussMeasure ≤
        Cvar * (r : ℝ) := by
      intro r
      have hμhi : μf ≤ 1 + L := hμf_le
      have hfb_iter : ∀ (i : ℕ) {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 →
          1 ≤ f (gaussMap^[i] x) ∧ f (gaussMap^[i] x) ≤ 1 + (L : ℝ) :=
        fun i _ hx => truncNegLog_iter_bounds hL_nn i hx
      have hint_g : ∀ j : ℕ, Integrable (fun x => f (gaussMap^[j] x) - μf) gaussMeasure := fun j => by
        refine Integrable.of_bound
          ((hm_f.comp (measurable_gaussMap.iterate j)).sub measurable_const).aestronglyMeasurable
          (1 + L) ?_
        filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
        have ⟨hlo, hhi⟩ := hfb_iter j hx
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
      have hint_prod : ∀ j k : ℕ,
          Integrable (fun x => (f (gaussMap^[j] x) - μf) * (f (gaussMap^[k] x) - μf)) gaussMeasure := by
        intro j k
        refine Integrable.of_bound
          (((hm_f.comp (measurable_gaussMap.iterate j)).sub measurable_const).mul
            ((hm_f.comp (measurable_gaussMap.iterate k)).sub measurable_const)).aestronglyMeasurable
          ((1 + L) ^ 2) ?_
        filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
        have ⟨hl1, hh1⟩ := hfb_iter j hx
        have ⟨hl2, hh2⟩ := hfb_iter k hx
        have h1 : |f (gaussMap^[j] x) - μf| ≤ 1 + L := by rw [abs_le]; constructor <;> linarith
        have h2 : |f (gaussMap^[k] x) - μf| ≤ 1 + L := by rw [abs_le]; constructor <;> linarith
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
      have hsq_eq : ∫ x, (∑ j ∈ range r, (f (gaussMap^[j] x) - μf)) ^ 2 ∂gaussMeasure =
          ∑ j ∈ range r, ∑ k ∈ range r,
            ∫ x, (f (gaussMap^[j] x) - μf) * (f (gaussMap^[k] x) - μf) ∂gaussMeasure := by
        have : (fun x => (∑ j ∈ range r, (f (gaussMap^[j] x) - μf)) ^ 2) =
            fun x => ∑ j ∈ range r, ∑ k ∈ range r, (f (gaussMap^[j] x) - μf) * (f (gaussMap^[k] x) - μf) :=
          funext fun x => by rw [sq, sum_mul_sum]
        rw [this, integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hint_prod j k)]
        exact sum_congr rfl fun j _ => integral_finsetSum _ fun k _ => hint_prod j k
      rw [hsq_eq]
      have hshift : ∀ j k : ℕ,
          ∫ x, (f (gaussMap^[j] x) - μf) * (f (gaussMap^[k] x) - μf) ∂gaussMeasure =
            ∫ x, (f x - μf) * (f (gaussMap^[if j ≤ k then k - j else j - k] x) - μf) ∂gaussMeasure := by
        intro j k
        have hcomp_eq : ∀ (a b : ℕ),
            ∫ x, (f x - μf) * (f (gaussMap^[b] x) - μf) ∂gaussMeasure =
              ∫ x, (f (gaussMap^[a] x) - μf) * (f (gaussMap^[b] (gaussMap^[a] x)) - μf) ∂gaussMeasure := by
          intro a b
          have hm_prod : Measurable (fun y => (f y - μf) * (f (gaussMap^[b] y) - μf)) :=
            (hm_f.sub measurable_const).mul ((hm_f.comp (measurable_gaussMap.iterate b)).sub measurable_const)
          have h := integral_map (μ := gaussMeasure) (φ := gaussMap^[a])
            (measurable_gaussMap.iterate a).aemeasurable hm_prod.aestronglyMeasurable
          rw [(gaussMap_measurePreserving.iterate a).map_eq] at h
          exact h
        by_cases hjk : j ≤ k
        · simp only [if_pos hjk]
          rw [hcomp_eq j (k - j)]
          exact integral_congr_ae (Eventually.of_forall fun x => by
            dsimp only; rw [← Function.iterate_add_apply, show k - j + j = k by omega])
        · simp only [if_neg hjk]
          rw [hcomp_eq k (j - k)]
          exact integral_congr_ae (Eventually.of_forall fun x => by
            dsimp only; rw [← Function.iterate_add_apply, show j - k + k = j by omega]; ring)
      have hdiag : ∫ x, (f x - μf) * (f x - μf) ∂gaussMeasure ≤ (1 + L) ^ 2 := by
        calc ∫ x, (f x - μf) * (f x - μf) ∂gaussMeasure
            ≤ ∫ _, ((1 + L) ^ 2 : ℝ) ∂gaussMeasure := integral_mono_ae (hint_prod 0 0) (integrable_const _) (by
              filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
              have hgb : |f x - μf| ≤ 1 + L := by rw [abs_le]; constructor <;> linarith [(hf_b x hx).1, (hf_b x hx).2]
              have := mul_le_mul hgb hgb (abs_nonneg _) (by linarith)
              rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _), ← sq] at this
              simpa only [sq] using this)
          _ = (1 + L) ^ 2 := by simp
      have hgeom : ∀ N : ℕ, ∑ m ∈ range N, gaussMixRho ^ m ≤ 1 / (1 - gaussMixRho) := fun N => by
        have hlt := gaussMixRho_lt_one
        have hpos := gaussMixRho_pos
        rw [geom_sum_eq hlt.ne]
        have : (gaussMixRho ^ N - 1) / (gaussMixRho - 1) = (1 - gaussMixRho ^ N) / (1 - gaussMixRho) := by
          have h1 : gaussMixRho - 1 ≠ 0 := by linarith
          have h2 : 1 - gaussMixRho ≠ 0 := by linarith
          field_simp [h1, h2]; ring
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hpos.le N]) (by linarith)
      calc ∑ j ∈ range r, ∑ k ∈ range r,
              ∫ x, (f (gaussMap^[j] x) - μf) * (f (gaussMap^[k] x) - μf) ∂gaussMeasure
          ≤ ∑ j ∈ range r, ∑ k ∈ range r,
              (if j = k then ((1 + (L : ℝ)) ^ 2) else gaussMixC * (1 + (L : ℝ)) ^ 2 *
                gaussMixRho ^ ((if j ≤ k then k - j else j - k) - 1)) := by
            refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
            rw [hshift j k]
            by_cases hjk : j = k
            · subst hjk; simpa using hdiag
            · simp only [if_neg hjk]
              have hm1 : 1 ≤ if j ≤ k then k - j else j - k := by split_ifs <;> omega
              exact (le_abs_self _).trans ((hcov _ hm1).trans_eq (by ring))
        _ ≤ ∑ _j ∈ range r, Cvar := by
            refine sum_le_sum fun j hj => ?_
            have hsplit : ∑ k ∈ range r,
                (if j = k then ((1 + (L : ℝ)) ^ 2) else gaussMixC * (1 + (L : ℝ)) ^ 2 *
                  gaussMixRho ^ ((if j ≤ k then k - j else j - k) - 1)) ≤
                (1 + (L : ℝ)) ^ 2 + 2 * (gaussMixC * (1 + (L : ℝ)) ^ 2 * ∑ m ∈ range r, gaussMixRho ^ m) := by
              have h1 : ∀ k ∈ range r,
                  (if j = k then ((1 + (L : ℝ)) ^ 2) else gaussMixC * (1 + (L : ℝ)) ^ 2 *
                    gaussMixRho ^ ((if j ≤ k then k - j else j - k) - 1)) ≤
                  (if k = j then ((1 + (L : ℝ)) ^ 2) else 0) +
                  (if j < k then gaussMixC * (1 + (L : ℝ)) ^ 2 * gaussMixRho ^ (k - j - 1) else 0) +
                  (if k < j then gaussMixC * (1 + (L : ℝ)) ^ 2 * gaussMixRho ^ (j - k - 1) else 0) := by
                intro k _
                rcases lt_trichotomy k j with hlt | heq | hgt
                · have h1 : ¬j = k := by omega
                  have h2 : ¬k = j := by omega
                  have h3 : ¬j < k := by omega
                  have h4 : ¬j ≤ k := by omega
                  simp [h1, h2, h3, h4, hlt]
                · subst heq; simp
                · have h1 : ¬j = k := by omega
                  have h2 : ¬k = j := by omega
                  have h3 : ¬k < j := by omega
                  have h4 : j ≤ k := by omega
                  simp [h1, h2, h3, h4, hgt]
              have hsum_le := sum_le_sum h1
              rw [sum_add_distrib, sum_add_distrib] at hsum_le
              have ha : ∑ k ∈ range r, (if k = j then (1 + (L : ℝ)) ^ 2 else 0) = (1 + (L : ℝ)) ^ 2 := by
                simp [Finset.mem_range.mp hj]
              have hj_lt : j < r := Finset.mem_range.mp hj
              have hb : ∑ k ∈ range r, (if j < k then gaussMixC * (1 + (L : ℝ)) ^ 2 * gaussMixRho ^ (k - j - 1) else 0) ≤
                  gaussMixC * (1 + (L : ℝ)) ^ 2 * ∑ m ∈ range r, gaussMixRho ^ m := by
                rw [mul_sum]
                calc ∑ k ∈ range r, (if j < k then gaussMixC * (1 + (L : ℝ)) ^ 2 * gaussMixRho ^ (k - j - 1) else 0)
                    = ∑ k ∈ (range r).filter (j < ·), gaussMixC * (1 + (L : ℝ)) ^ 2 * gaussMixRho ^ (k - j - 1) := by
                      rw [sum_filter]
                  _ = ∑ m ∈ ((range r).filter (j < ·)).image (fun k => k - j - 1),
                        gaussMixC * (1 + (L : ℝ)) ^ 2 * gaussMixRho ^ m := by
                      rw [sum_image]
                      intro a ha b hb hab
                      dsimp only at hab
                      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb; omega
                  _ ≤ ∑ m ∈ range r, gaussMixC * (1 + (L : ℝ)) ^ 2 * gaussMixRho ^ m := by
                      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by
                        have := gaussMixC_pos; have := gaussMixRho_pos; positivity)
                      intro m hm
                      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
                      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
              have hc : ∑ k ∈ range r, (if k < j then gaussMixC * (1 + (L : ℝ)) ^ 2 * gaussMixRho ^ (j - k - 1) else 0) ≤
                  gaussMixC * (1 + (L : ℝ)) ^ 2 * ∑ m ∈ range r, gaussMixRho ^ m := by
                rw [mul_sum]
                calc ∑ k ∈ range r, (if k < j then gaussMixC * (1 + (L : ℝ)) ^ 2 * gaussMixRho ^ (j - k - 1) else 0)
                    = ∑ k ∈ (range r).filter (· < j), gaussMixC * (1 + (L : ℝ)) ^ 2 * gaussMixRho ^ (j - k - 1) := by
                      rw [sum_filter]
                  _ = ∑ m ∈ ((range r).filter (· < j)).image (fun k => j - k - 1),
                        gaussMixC * (1 + (L : ℝ)) ^ 2 * gaussMixRho ^ m := by
                      rw [sum_image]
                      intro a ha b hb hab
                      dsimp only at hab
                      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb; omega
                  _ ≤ ∑ m ∈ range r, gaussMixC * (1 + (L : ℝ)) ^ 2 * gaussMixRho ^ m := by
                      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by
                        have := gaussMixC_pos; have := gaussMixRho_pos; positivity)
                      intro m hm
                      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
                      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
              linarith
            have hg_bd := hgeom r
            have hC_nn : 0 ≤ gaussMixC * (1 + L) ^ 2 := by have := gaussMixC_pos; positivity
            calc _ ≤ (1 + L) ^ 2 + 2 * (gaussMixC * (1 + L) ^ 2 * (1 / (1 - gaussMixRho))) := by
                  nlinarith
              _ = Cvar := by simp only [Cvar]; ring
        _ = Cvar * (r : ℝ) := by simp [mul_comm]
    obtain ⟨R0, hR0⟩ := exists_nat_gt (max (8 * Real.log 2 / ε) (8 * Cvar / (δ' * ε ^ 2)) + 2)
    refine ⟨R0, fun r hr => ?_⟩
    have hr_ge2 : 2 ≤ r := by
      have : (2 : ℝ) < R0 := by
        have : 0 ≤ max (8 * Real.log 2 / ε) (8 * Cvar / (δ' * ε ^ 2)) := le_trans (by positivity) (le_max_left _ _)
        linarith
      exact_mod_cast (by linarith [show (R0 : ℝ) ≤ r by exact_mod_cast hr] : (2 : ℝ) ≤ r)
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hlog2_small : Real.log 2 / (r : ℝ) ≤ ε / 8 := by
      have h1 : 8 * Real.log 2 / ε < (r : ℝ) :=
        lt_of_le_of_lt (le_max_left _ _) (by linarith [show (R0 : ℝ) ≤ r by exact_mod_cast hr])
      rw [div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 8)]
      have := (div_lt_iff₀ hε).mp h1; linarith
    have hcheb_small : Cvar / ((r : ℝ) * (ε / 2) ^ 2) < δ' / 2 := by
      have h1 : 8 * Cvar / (δ' * ε ^ 2) < (r : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) (by linarith [show (R0 : ℝ) ≤ r by exact_mod_cast hr])
      have h2 := (div_lt_iff₀ (by positivity : 0 < δ' * ε ^ 2)).mp h1
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    set bad := {α : ℝ | ε < |(1 / (r : ℝ)) * Real.log (convQ α r : ℝ) - cKL|}
    set bad1 := {α : ℝ | ε / 2 < |(1 / (r : ℝ)) * (∑ j ∈ range r, f (gaussMap^[j] α)) - μf|}
    set bad2 := {α : ℝ | ε / 4 < (1 / (r : ℝ)) * ∑ j ∈ range r,
      ((-Real.log (gaussMap^[j] α)) - min (-Real.log (gaussMap^[j] α)) (L : ℝ))}
    have hm_bad1 : MeasurableSet bad1 :=
      measurableSet_lt measurable_const (((measurable_const.mul
        (Finset.measurable_sum (range r) fun j _ => hm_f.comp (measurable_gaussMap.iterate j))).sub
        measurable_const).abs)
    have hm_bad2 : MeasurableSet bad2 :=
      measurableSet_lt measurable_const (measurable_const.mul
        (Finset.measurable_sum (range r) fun j _ =>
          ((Real.measurable_log.neg.sub (Real.measurable_log.neg.min measurable_const)).comp
            (measurable_gaussMap.iterate j))))
    have hm_bad : MeasurableSet bad := by
      have hm_q : Measurable (fun α : ℝ => convQ α r) := by
        have hm_d : ∀ j : ℕ, Measurable (fun α : ℝ => cfDigit α j) := fun j =>
          (Nat.measurable_floor.comp (measurable_const.div
            (by have : (fun α => cfAlpha α j) = gaussMap^[j] := funext fun α => (gaussMap_iter_eq_cfAlpha α j).symm
                rw [this]; exact measurable_gaussMap.iterate j)))
        have hm_p : ∀ k : ℕ, Measurable (fun α : ℝ => (convPair α k).1) ∧ Measurable (fun α : ℝ => (convPair α k).2) := by
          intro k
          induction k using Nat.strongRecOn with
          | ind k ih =>
              cases k with
              | zero => exact ⟨measurable_const, measurable_const⟩
              | succ k =>
                  cases k with
                  | zero => exact ⟨measurable_const, hm_d 0⟩
                  | succ j =>
                      have h0 := ih j (by omega)
                      have h1 := ih (j + 1) (by omega)
                      exact ⟨((hm_d (j + 1)).mul h1.1).add h0.1, ((hm_d (j + 1)).mul h1.2).add h0.2⟩
        exact (hm_p r).2
      exact measurableSet_lt measurable_const
        (((measurable_const.mul (Real.measurable_log.comp
          ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hm_q))).sub measurable_const).abs)
    have hsub_ae : ∀ᵐ α ∂gaussMeasure, α ∈ bad → α ∈ bad1 ∪ bad2 := by
      filter_upwards [ae_mem_Ioo_gaussMeasure, ae_irrational_gaussMeasure] with α hα hi hbad
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      have h1 : |(1 / (r : ℝ)) * (∑ j ∈ range r, f (gaussMap^[j] α)) - μf| ≤ ε / 2 :=
        le_of_not_gt hnot.1
      have h2 : (1 / (r : ℝ)) * ∑ j ∈ range r,
          ((-Real.log (gaussMap^[j] α)) - min (-Real.log (gaussMap^[j] α)) (L : ℝ)) ≤ ε / 4 :=
        le_of_not_gt hnot.2
      have h2_nn : 0 ≤ (1 / (r : ℝ)) * ∑ j ∈ range r,
          ((-Real.log (gaussMap^[j] α)) - min (-Real.log (gaussMap^[j] α)) (L : ℝ)) :=
        mul_nonneg (by positivity) (sum_nonneg fun j _ => sub_nonneg.mpr (min_le_left _ _))
      have hlogq := log_convQ_approx hα.1 hα.2 hi (r - 1)
      rw [show r - 1 + 1 = r by omega] at hlogq
      have hsum_eq : ∑ j ∈ range r, (-Real.log (cfAlpha α j)) =
          (∑ j ∈ range r, f (gaussMap^[j] α)) - (r : ℝ) +
            ∑ j ∈ range r, ((-Real.log (gaussMap^[j] α)) - min (-Real.log (gaussMap^[j] α)) (L : ℝ)) := by
        have hrw : ∑ j ∈ range r, (-Real.log (cfAlpha α j)) =
            ∑ j ∈ range r, (-Real.log (gaussMap^[j] α)) :=
          sum_congr rfl fun j _ => by rw [gaussMap_iter_eq_cfAlpha]
        rw [hrw]
        have : ∑ j ∈ range r, (-Real.log (gaussMap^[j] α)) =
            ∑ j ∈ range r, (f (gaussMap^[j] α) - 1 +
              ((-Real.log (gaussMap^[j] α)) - min (-Real.log (gaussMap^[j] α)) (L : ℝ))) :=
          sum_congr rfl fun j _ => by simp [f, truncNegLog]
        rw [this, sum_add_distrib, sum_sub_distrib]; simp
      have hdiv_log : |(1 / (r : ℝ)) * Real.log (convQ α r : ℝ) -
          (1 / (r : ℝ)) * ∑ j ∈ range r, (-Real.log (cfAlpha α j))| ≤ Real.log 2 / (r : ℝ) := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / r)]
        calc (1 / (r : ℝ)) * |Real.log (convQ α r : ℝ) - ∑ j ∈ range r, (-Real.log (cfAlpha α j))|
            ≤ (1 / (r : ℝ)) * Real.log 2 := mul_le_mul_of_nonneg_left hlogq (by positivity)
          _ = Real.log 2 / (r : ℝ) := by ring
      have hμ_diff_abs : |(μf - 1) - cKL| < ε / 8 := by
        have h := htail_val.2.trans_le (min_le_left _ _)
        rw [abs_lt]; constructor <;> linarith [hμf_diff, htail_val.1]
      have htri : |(1 / (r : ℝ)) * Real.log (convQ α r : ℝ) - cKL| ≤ ε := by
        have hrew : (1 / (r : ℝ)) * ∑ j ∈ range r, (-Real.log (cfAlpha α j)) - cKL =
            ((1 / (r : ℝ)) * (∑ j ∈ range r, f (gaussMap^[j] α)) - μf) +
            ((μf - 1) - cKL) +
            ((1 / (r : ℝ)) * ∑ j ∈ range r,
              ((-Real.log (gaussMap^[j] α)) - min (-Real.log (gaussMap^[j] α)) (L : ℝ))) := by
          rw [hsum_eq]; field_simp [hr_pos.ne']; ring
        have ha1 := abs_sub_le ((1 / (r : ℝ)) * Real.log (convQ α r : ℝ))
          ((1 / (r : ℝ)) * ∑ j ∈ range r, (-Real.log (cfAlpha α j))) cKL
        rw [hrew] at ha1
        have ha2 := abs_add_le
          (((1 / (r : ℝ)) * (∑ j ∈ range r, f (gaussMap^[j] α)) - μf) + ((μf - 1) - cKL))
          ((1 / (r : ℝ)) * ∑ j ∈ range r,
            ((-Real.log (gaussMap^[j] α)) - min (-Real.log (gaussMap^[j] α)) (L : ℝ)))
        have ha3 := abs_add_le
          ((1 / (r : ℝ)) * (∑ j ∈ range r, f (gaussMap^[j] α)) - μf)
          ((μf - 1) - cKL)
        rw [abs_of_nonneg h2_nn] at ha2
        linarith [hdiv_log, hlog2_small, h1, h2, hμ_diff_abs, ha1, ha2, ha3]
      exact (not_lt_of_ge htri) hbad
    have hbad1_le : gaussMeasure.real bad1 ≤ Cvar / ((r : ℝ) * (ε / 2) ^ 2) := by
      have hhint : Integrable (fun x => (∑ j ∈ range r, (f (gaussMap^[j] x) - μf)) ^ 2) gaussMeasure := by
        refine Integrable.of_bound
          ((Finset.measurable_sum (range r) fun j _ =>
            (hm_f.comp (measurable_gaussMap.iterate j)).sub measurable_const).pow_const 2).aestronglyMeasurable
          (((r : ℝ) * (1 + L)) ^ 2) ?_
        filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hμhi : μf ≤ 1 + L := by
          calc μf ≤ ∫ _, (1 + (L : ℝ)) ∂gaussMeasure := integral_mono_ae
                (Integrable.of_bound hm_f.aestronglyMeasurable (1 + L) (by
                  filter_upwards [ae_mem_Ioo_gaussMeasure] with y hy
                  rw [Real.norm_eq_abs, abs_of_pos (by linarith [(hf_b y hy).1])]; exact (hf_b y hy).2))
                (integrable_const _) (by filter_upwards [ae_mem_Ioo_gaussMeasure] with y hy; exact (hf_b y hy).2)
            _ = 1 + L := by simp
        have hs_bd : |∑ j ∈ range r, (f (gaussMap^[j] x) - μf)| ≤ (r : ℝ) * (1 + L) := by
          calc |∑ j ∈ range r, (f (gaussMap^[j] x) - μf)|
              ≤ ∑ j ∈ range r, |f (gaussMap^[j] x) - μf| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ range r, (1 + (L : ℝ)) := sum_le_sum fun j _ => by
                have hlo : 1 ≤ f (gaussMap^[j] x) := by
                  cases j with
                  | zero => exact (hf_b x hx).1
                  | succ t =>
                      rw [Function.iterate_succ_apply']
                      by_cases h0 : gaussMap (gaussMap^[t] x) = 0
                      · rw [h0]; simp [f, truncNegLog]
                      · exact (truncNegLog_bounds hL_nn
                          ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h0), (Int.fract_lt_one _).le⟩).1
                have hhi : f (gaussMap^[j] x) ≤ 1 + (L : ℝ) := by
                  cases j with
                  | zero => exact (hf_b x hx).2
                  | succ t =>
                      rw [Function.iterate_succ_apply']
                      by_cases h0 : gaussMap (gaussMap^[t] x) = 0
                      · rw [h0]; simp [f, truncNegLog]
                      · exact (truncNegLog_bounds hL_nn
                          ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h0), (Int.fract_lt_one _).le⟩).2
                rw [abs_le]; constructor <;> linarith
            _ = (r : ℝ) * (1 + (L : ℝ)) := by simp; ring
        have := mul_le_mul hs_bd hs_bd (abs_nonneg _) (by positivity)
        rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _), ← sq] at this
        simpa only [sq] using this
      have hmarkov : (((r : ℝ) * (ε / 2)) ^ 2) * gaussMeasure.real bad1 ≤
          ∫ x, (∑ j ∈ range r, (f (gaussMap^[j] x) - μf)) ^ 2 ∂gaussMeasure := by
        have : (((r : ℝ) * (ε / 2)) ^ 2) * gaussMeasure.real bad1 =
            ∫ x, bad1.indicator (fun _ => ((r : ℝ) * (ε / 2)) ^ 2) x ∂gaussMeasure := by
          rw [integral_indicator_const _ hm_bad1, smul_eq_mul, mul_comm]
        rw [this]
        refine integral_mono_ae ((integrable_const _).indicator hm_bad1) hhint (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ bad1
        · simp only [Set.indicator_of_mem hx]
          have hgt : (r : ℝ) * (ε / 2) < |∑ j ∈ range r, (f (gaussMap^[j] x) - μf)| := by
            have := mul_lt_mul_of_pos_left hx hr_pos
            have heq : (r : ℝ) * |(1 / (r : ℝ)) * (∑ j ∈ range r, f (gaussMap^[j] x)) - μf| =
                |∑ j ∈ range r, (f (gaussMap^[j] x) - μf)| := by
              rw [← abs_of_pos hr_pos, ← abs_mul]
              congr 1; rw [sum_sub_distrib]; simp; field_simp [hr_pos.ne']
            linarith
          have hsq := sq_le_sq' (by linarith [abs_nonneg (∑ j ∈ range r, (f (gaussMap^[j] x) - μf)), mul_pos hr_pos (half_pos hε)]) hgt.le
          simpa [sq_abs] using hsq
        · simp only [Set.indicator_of_notMem hx]; exact sq_nonneg _
      have htot := hmarkov.trans (hvar r)
      rw [le_div_iff₀ (by positivity : 0 < (r : ℝ) * (ε / 2) ^ 2)]
      have hpos_r : (0 : ℝ) < r := hr_pos
      nlinarith
    have hbad2_le : gaussMeasure.real bad2 < δ' / 2 := by
      have htail_int : Integrable (fun x => (-Real.log x) - min (-Real.log x) (L : ℝ)) gaussMeasure :=
        integrable_neg_log_gaussMeasure.sub (Integrable.of_bound
          (Real.measurable_log.neg.min measurable_const).aestronglyMeasurable L (by
            filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
            have hnn : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min hnn hL_nn)]; exact min_le_right _ _))
      have hint_s : Integrable (fun x => (1 / (r : ℝ)) * ∑ j ∈ range r,
          ((-Real.log (gaussMap^[j] x)) - min (-Real.log (gaussMap^[j] x)) (L : ℝ))) gaussMeasure :=
        (integrable_finsetSum _ fun j _ => (gaussMap_measurePreserving.iterate j).integrable_comp_of_integrable
          htail_int).const_mul _
      have hmarkov : (ε / 4) * gaussMeasure.real bad2 ≤
          ∫ x, (1 / (r : ℝ)) * ∑ j ∈ range r,
            ((-Real.log (gaussMap^[j] x)) - min (-Real.log (gaussMap^[j] x)) (L : ℝ)) ∂gaussMeasure := by
        have : (ε / 4) * gaussMeasure.real bad2 = ∫ x, bad2.indicator (fun _ => ε / 4) x ∂gaussMeasure := by
          rw [integral_indicator_const _ hm_bad2, smul_eq_mul, mul_comm]
        rw [this]
        refine integral_mono_ae ((integrable_const _).indicator hm_bad2) hint_s (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ bad2
        · simp only [Set.indicator_of_mem hx]; exact hx.le
        · simp only [Set.indicator_of_notMem hx]
          exact mul_nonneg (by positivity) (sum_nonneg fun j _ => sub_nonneg.mpr (min_le_left _ _))
      have hmean : ∫ x, (1 / (r : ℝ)) * ∑ j ∈ range r,
          ((-Real.log (gaussMap^[j] x)) - min (-Real.log (gaussMap^[j] x)) (L : ℝ)) ∂gaussMeasure =
          ∫ x, ((-Real.log x) - min (-Real.log x) (L : ℝ)) ∂gaussMeasure := by
        rw [integral_const_mul]
        have hterm_int : ∀ j ∈ range r, Integrable (fun x =>
            (-Real.log (gaussMap^[j] x)) - min (-Real.log (gaussMap^[j] x)) (L : ℝ)) gaussMeasure :=
          fun j _ => (gaussMap_measurePreserving.iterate j).integrable_comp_of_integrable htail_int
        rw [integral_finsetSum (range r) hterm_int]
        have hconst : ∑ j ∈ range r, ∫ x, ((-Real.log (gaussMap^[j] x)) - min (-Real.log (gaussMap^[j] x)) (L : ℝ)) ∂gaussMeasure =
            (r : ℝ) * ∫ x, ((-Real.log x) - min (-Real.log x) (L : ℝ)) ∂gaussMeasure := by
          calc _ = ∑ _j ∈ range r, ∫ x, ((-Real.log x) - min (-Real.log x) (L : ℝ)) ∂gaussMeasure :=
                sum_congr rfl fun j _ => by
                  have h := integral_map (μ := gaussMeasure) (φ := gaussMap^[j])
                    (f := fun x => (-Real.log x) - min (-Real.log x) (L : ℝ))
                    (measurable_gaussMap.iterate j).aemeasurable
                    (Real.measurable_log.neg.sub (Real.measurable_log.neg.min measurable_const)).aestronglyMeasurable
                  rw [(gaussMap_measurePreserving.iterate j).map_eq] at h
                  exact h.symm
            _ = _ := by simp
        rw [hconst]; field_simp [hr_pos.ne']
      rw [hmean] at hmarkov
      have hlt := htail_val.2.trans_le (min_le_right _ _)
      nlinarith
    have hgauss_lt : gaussMeasure.real bad < δ' := by
      have hle1 : gaussMeasure bad ≤ gaussMeasure (bad1 ∪ bad2) :=
        measure_mono_ae (by filter_upwards [hsub_ae] with α hα h; exact hα h)
      have hle2 : gaussMeasure.real bad ≤ gaussMeasure.real bad1 + gaussMeasure.real bad2 := by
        have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
          (hle1.trans (measure_union_le (μ := gaussMeasure) bad1 bad2))
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
        simpa only [measureReal_def] using h
      linarith
    have hvol_le := volume_restrict_Ioo_real_le_gauss hm_bad
    have hvol_nn : 0 ≤ (volume.restrict (Ioo (0 : ℝ) 1)).real bad := ENNReal.toReal_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hvol_nn]
    have : (2 * Real.log 2) * δ' = δ := by dsimp [δ']; field_simp [hlog2.ne']
    nlinarith
  refine ⟨volume_restrict_Ioo_real_le_gauss, psi_mixing_cone_func, cylMap_injOn, cylSet_eq_Ioo, measurableSet_cylSet, cylSet_subset_Ioo, volume_cylSet, cylMap_irrational, cylMap_cfAlpha_and_digits, cylTuple_eq_convPair, cylSet_disjoint_of_ne, mem_cylSet_iff_digits, psi_mixing_cyl_gauss, psi_mixing_cyl_vol, vol_cyl_nonneg_bounds, volume_preimage_gaussMap_le, volume_digit_gt, gaussMeasure_digit_eq_bounds, truncNegLog_bounds, transferOp_truncNegLog_mem_cone, integral_neg_log_gaussMeasure, integrable_neg_log_gaussMeasure, log_convQ_approx, truncNegLog_iter_bounds⟩

set_option maxHeartbeats 4000000 in
lemma fourier_tools_bundle :
  let eChar : ℤ → ℝ → ℂ := fun k u => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))
  let fcoeff : (ℝ → ℂ) → ℤ → ℂ := fun g k => ∫ u in (0 : ℝ)..1, g u * eChar (-k) u
  let fejerKernel : ℕ → ℝ → ℝ := fun K x => (1 / (K : ℝ)) * ‖∑ j ∈ Finset.range K, eChar (j : ℤ) x‖ ^ 2
  let periodicBump : ℝ → ℝ → ℝ := fun δ t => max 0 (min 1 ((2 * δ - min (Int.fract t) (1 - Int.fract t)) / δ))
  (∀ (k : ℤ) (u : ℝ), ‖eChar k u‖ = 1) ∧
  (∀ (k : ℤ) (u v : ℝ), eChar k (u + v) = eChar k u * eChar k v) ∧
  (∀ (k : ℤ) (u : ℝ) (m : ℤ), eChar k (u + m) = eChar k u) ∧
  (∀ (u : ℝ), eChar 0 u = 1) ∧
  (∀ (k : ℤ), Continuous (eChar k)) ∧
  (∀ (K : ℕ) (x : ℝ), 0 ≤ fejerKernel K x) ∧
  (∀ (K : ℕ), Continuous (fejerKernel K)) ∧
  (∀ {K : ℕ} (hK : 1 ≤ K), ∫ x in (0 : ℝ)..1, fejerKernel K x = 1) ∧
  (∀ {K : ℕ} (hK : 1 ≤ K) {δ x : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hx : x ∈ Icc δ (1 - δ)), fejerKernel K x ≤ 1 / (4 * (K : ℝ) * δ ^ 2)) ∧
  (∀ (K : ℕ) (hK : 1 ≤ K) (u : ℝ), fejerKernel K u ≤ (K : ℝ)) ∧
  (∀ {K : ℕ} (hK : 1 ≤ K) {B : ℝ} (f : ℝ → ℂ)
    (hf_m : Measurable f) (hf_per : ∀ x : ℝ, f (x + 1) = f x) (hf_bd : ∀ x : ℝ, ‖f x‖ ≤ B) (t : ℝ), ∫ y in (0 : ℝ)..1, f (t - y) * ((fejerKernel K y : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ),
        (((1 - |(k : ℝ)| / (K : ℝ) : ℝ) : ℂ) * fcoeff f k) * eChar k t) ∧
  (∀ {K : ℕ} (hK : 1 ≤ K) (u : ℝ), |(Int.fract u * (1 - Int.fract u) - 1 / 6) +
        (1 / Real.pi ^ 2) * ∑ m ∈ Finset.Icc 1 (K - 1),
          (1 - (m : ℝ) / (K : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * u) / (m : ℝ) ^ 2)| ≤
      (3 + Real.log (K : ℝ)) / (Real.pi ^ 2 * (K : ℝ))) ∧
  (∀ {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ < 1 / 8), ∃ (K : ℕ) (c : ℤ → ℂ),
      1 ≤ K ∧ c 0 = ((12 * δ : ℝ) : ℂ) ∧
      (∀ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ), ‖c k‖ ≤ 2) ∧
      (∀ t : ℝ, 0 ≤ (∑ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ), c k * eChar k t).re) ∧
      (∀ t : ℝ, min (Int.fract t) (1 - Int.fract t) ≤ δ →
        1 ≤ (∑ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ), c k * eChar k t).re)) ∧
  (∃ (K : ℕ) (c : ℤ → ℂ),
      K = 2000 ∧ c 0 = ((3 / 10 : ℝ) : ℂ) ∧
      (∀ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ), ‖c k‖ ≤ 1) ∧
      (∀ t : ℝ, (1 : ℝ) - (if Int.fract t ∈ Icc (4 / 10 : ℝ) (9 / 10) then 1 else 0) ≤
        (21 / 20 : ℝ) - (∑ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ), c k * eChar k t).re)) ∧
  (∀ {K : ℕ} (hK : 1 ≤ K) {η B ε₀ : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (hB : 0 ≤ B) (hε₀ : 0 ≤ ε₀)
    (g : ℝ → ℝ → ℝ) (hg_meas : Measurable (Function.uncurry g))
    (hg_per1 : ∀ x y, g (x + 1) y = g x y) (hg_per2 : ∀ x y, g x (y + 1) = g x y)
    (hg_bd : ∀ x y, |g x y| ≤ B), let S := Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ)
    let P : ℝ → ℝ → ℝ := fun x y =>
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g (x - u) (y - v) * fejerKernel K u * fejerKernel K v
    ∃ c : ℤ → ℤ → ℂ,
      c 0 0 = ((∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g u v : ℝ) : ℂ) ∧
      (∀ k₁ ∈ S, ∀ k₂ ∈ S, ‖c k₁ k₂‖ ≤ B) ∧
      (∀ x y : ℝ, P x y = (∑ k₁ ∈ S, ∑ k₂ ∈ S, c k₁ k₂ * eChar k₁ x * eChar k₂ y).re) ∧
      (∀ x y : ℝ, |P x y| ≤ B) ∧
      (∀ x y : ℝ,
        (∀ u v : ℝ, min (Int.fract u) (1 - Int.fract u) ≤ η →
          min (Int.fract v) (1 - Int.fract v) ≤ η → |g (x - u) (y - v) - g x y| ≤ ε₀) →
        |P x y - g x y| ≤ ε₀ + B / ((K : ℝ) * η ^ 2))) := by
  intro eChar fcoeff fejerKernel periodicBump
  have eChar_norm (k : ℤ) (u : ℝ) : ‖eChar k u‖ = 1 := by
    simp only [eChar, Complex.norm_exp]
    have : (2 * ↑Real.pi * Complex.I * ↑k * ↑u : ℂ).re = 0 := by simp
    rw [this, Real.exp_zero]
  have eChar_add (k : ℤ) (u v : ℝ) : eChar k (u + v) = eChar k u * eChar k v := by
    simp only [eChar, ← Complex.exp_add]; push_cast; ring_nf
  have eChar_add_int (k : ℤ) (u : ℝ) (m : ℤ) : eChar k (u + m) = eChar k u := by
    rw [eChar_add]
    have : eChar k (m : ℝ) = 1 := by
      simp only [eChar]
      rw [show 2 * ↑Real.pi * Complex.I * ↑k * ↑(m : ℝ) = ((k * m : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    rw [this, mul_one]
  have eChar_fract (k : ℤ) (u : ℝ) : eChar k (Int.fract u) = eChar k u := by
    have h := eChar_add_int k (Int.fract u) ⌊u⌋
    rw [Int.fract_add_floor] at h
    exact h.symm
  have eChar_zero (u : ℝ) : eChar 0 u = 1 := by simp [eChar]
  have eChar_eval_zero (k : ℤ) : eChar k 0 = 1 := by simp [eChar]
  have eChar_eval_one (k : ℤ) : eChar k 1 = 1 := by
    simpa [zero_add] using (eChar_add_int k 0 1).trans (eChar_eval_zero k)
  have eChar_mul_index (j k : ℤ) (u : ℝ) : eChar j u * eChar k u = eChar (j + k) u := by
    simp only [eChar, ← Complex.exp_add]; push_cast; ring_nf
  have eChar_continuous (k : ℤ) : Continuous (eChar k) := by
    unfold eChar
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hasDerivAt_eChar (k : ℤ) (u : ℝ) :
      HasDerivAt (eChar k) (2 * Real.pi * Complex.I * (k : ℂ) * eChar k u) u := by
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hlin : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
    have heq : eChar k = fun t : ℝ => Complex.exp (c * (t : ℂ)) := by
      funext t; simp only [eChar, c]
    rw [heq]
    exact ((Complex.hasDerivAt_exp (c * (u : ℂ))).comp u hlin).congr_deriv (by ring)
  have fcoeff_norm_le {g : ℝ → ℂ} {M : ℝ} (hM : ∀ u ∈ Icc (0 : ℝ) 1, ‖g u‖ ≤ M) (k : ℤ) :
      ‖fcoeff g k‖ ≤ M := by
    unfold fcoeff
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := M)
      (f := fun u => g u * eChar (-k) u) fun u hu => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        rw [norm_mul, eChar_norm, mul_one]
        exact hM u ⟨hu.1.le, hu.2⟩
    simpa using h
  have fcoeff_ibp_once {g g' : ℝ → ℂ} (hper : g 0 = g 1)
      (hg : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' u) u)
      (hg'_cont : ContinuousOn g' (Icc (0 : ℝ) 1)) {k : ℤ} (hk : k ≠ 0) :
      fcoeff g k = fcoeff g' k / (2 * Real.pi * Complex.I * (k : ℂ)) := by
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc_ne : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero) (by exact_mod_cast hk)
    let F : ℝ → ℂ := fun u => -(g u * eChar (-k) u / c)
    have hF_d : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (g u * eChar (-k) u - g' u * eChar (-k) u / c) u := fun u hu => by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have he_d : HasDerivAt (eChar (-k)) (-c * eChar (-k) u) u :=
        (hasDerivAt_eChar (-k) u).congr_deriv (by simp only [c]; push_cast; ring)
      refine (((hg u hu).mul he_d).div_const c).neg.congr_deriv ?_
      field_simp [hc_ne]; ring
    have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := fun u hu => (hg u hu).continuousAt.continuousWithinAt
    have he_cont : ContinuousOn (eChar (-k)) (Icc (0 : ℝ) 1) := (eChar_continuous (-k)).continuousOn
    have hi1 : IntervalIntegrable (fun u => g u * eChar (-k) u) volume 0 1 :=
      (hg_cont.mul he_cont).intervalIntegrable_of_Icc (by norm_num)
    have hi2 : IntervalIntegrable (fun u => g' u * eChar (-k) u / c) volume 0 1 :=
      ((hg'_cont.mul he_cont).div_const c).intervalIntegrable_of_Icc (by norm_num)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d (hi1.sub hi2)
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_div] at hftc
    have hF01 : F 1 - F 0 = 0 := by simp only [F, eChar_eval_one, eChar_eval_zero, hper]; ring
    rw [hF01] at hftc
    unfold fcoeff; linear_combination hftc
  have periodic_add_int {α : Type} {g : ℝ → α} (hper : ∀ x : ℝ, g (x + 1) = g x) (x : ℝ) (m : ℤ) :
      g (x + m) = g x := by
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
        rw [show x + ((n : ℤ) + 1 : ℤ) = (x + ((n : ℕ) : ℤ)) + 1 by push_cast; ring, hper, ih]
    | pred n ih =>
        have h := hper (x + (-(n : ℤ) - 1 : ℤ))
        rw [show x + (-(n : ℤ) - 1 : ℤ) + 1 = x + (-(n : ℤ) : ℤ) by push_cast; ring] at h
        exact h.symm.trans ih
  have fejerKernel_nonneg (K : ℕ) (x : ℝ) : 0 ≤ fejerKernel K x := by
    unfold fejerKernel; positivity
  have fejerKernel_continuous (K : ℕ) : Continuous (fejerKernel K) := by
    unfold fejerKernel
    exact continuous_const.mul ((continuous_pow 2).comp
      (continuous_norm.comp (continuous_finsetSum (Finset.range K) fun j _ => eChar_continuous (j : ℤ))))
  have fejerKernel_eq_sum {K : ℕ} (hK : 1 ≤ K) (x : ℝ) :
      ((fejerKernel K x : ℝ) : ℂ) =
        ∑ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ),
          ((1 - |(k : ℝ)| / (K : ℝ) : ℝ) : ℂ) * eChar k x := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hsq : ((‖∑ j ∈ Finset.range K, eChar (j : ℤ) x‖ ^ 2 : ℝ) : ℂ) =
        (∑ j ∈ Finset.range K, eChar (j : ℤ) x) * (∑ l ∈ Finset.range K, eChar (-(l : ℤ)) x) := by
      have hconj : starRingEnd ℂ (∑ l ∈ Finset.range K, eChar (l : ℤ) x) =
          ∑ l ∈ Finset.range K, eChar (-(l : ℤ)) x := by
        rw [map_sum]; refine Finset.sum_congr rfl fun l _ => ?_
        dsimp only [eChar]; rw [← Complex.exp_conj]
        congr 1; simp [map_mul, Complex.conj_ofReal, map_ofNat]
      rw [← hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hprod : (∑ j ∈ Finset.range K, eChar (j : ℤ) x) * (∑ l ∈ Finset.range K, eChar (-(l : ℤ)) x) =
        ∑ p ∈ Finset.range K ×ˢ Finset.range K, eChar ((p.1 : ℤ) - (p.2 : ℤ)) x := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      rw [eChar_mul_index, sub_eq_add_neg]
    have hcount : ∀ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ),
        (((Finset.range K ×ˢ Finset.range K).filter fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = k).card : ℝ) =
          (K : ℝ) - |(k : ℝ)| := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hcard : ((Finset.range K ×ˢ Finset.range K).filter fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = k).card =
          K - k.natAbs := by
        rcases le_or_gt 0 k with hk0 | hk0
        · have heq : ((Finset.range K ×ˢ Finset.range K).filter fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = k) =
              (Finset.range (K - k.natAbs)).image (fun l : ℕ => (l + k.natAbs, l)) := by
            ext ⟨j, l⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
              Finset.mem_image, Prod.mk.injEq]
            exact ⟨fun ⟨⟨hj, hl⟩, hd⟩ => ⟨l, by omega, by omega, rfl⟩,
              fun ⟨m, hm, h1, h2⟩ => ⟨⟨by omega, by omega⟩, by omega⟩⟩
          rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
        · have heq : ((Finset.range K ×ˢ Finset.range K).filter fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = k) =
              (Finset.range (K - k.natAbs)).image (fun j : ℕ => (j, j + k.natAbs)) := by
            ext ⟨j, l⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
              Finset.mem_image, Prod.mk.injEq]
            exact ⟨fun ⟨⟨hj, hl⟩, hd⟩ => ⟨j, by omega, rfl, by omega⟩,
              fun ⟨m, hm, h1, h2⟩ => ⟨⟨by omega, by omega⟩, by omega⟩⟩
          rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
      rw [hcard, Nat.cast_sub (by omega : k.natAbs ≤ K)]
      congr 1; rw [← Int.cast_abs]; exact congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs k)
    dsimp only [fejerKernel]; rw [Complex.ofReal_mul, hsq, hprod]
    have hfiber : ∑ p ∈ Finset.range K ×ˢ Finset.range K, eChar ((p.1 : ℤ) - (p.2 : ℤ)) x =
        ∑ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ),
          (((Finset.range K ×ˢ Finset.range K).filter fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = k).card : ℂ) * eChar k x := by
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
        (t := Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ))
        (fun p hp => by simp only [Finset.mem_product, Finset.mem_range] at hp; simp only [Finset.mem_Icc]; omega)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const, nsmul_eq_mul]
    rw [hfiber, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hc := hcount k hk
    rw [← mul_assoc]; congr 1
    have hmul : ((1 / (K : ℝ) : ℝ) : ℂ) *
        (((Finset.range K ×ˢ Finset.range K).filter fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = k).card : ℂ) =
        (((1 / (K : ℝ)) * ((K : ℝ) - |(k : ℝ)|) : ℝ) : ℂ) := by
      exact_mod_cast congrArg ((1 / (K : ℝ)) * ·) hc
    rw [hmul]; congr 1; field_simp [hKpos.ne']
  have fejerKernel_integral {K : ℕ} (hK : 1 ≤ K) :
      ∫ x in (0 : ℝ)..1, fejerKernel K x = 1 := by
    have h1 : ((∫ x in (0 : ℝ)..1, fejerKernel K x : ℝ) : ℂ) =
        ∫ x in (0 : ℝ)..1, ((fejerKernel K x : ℝ) : ℂ) := intervalIntegral.integral_ofReal.symm
    have h2 : ∫ x in (0 : ℝ)..1, ((fejerKernel K x : ℝ) : ℂ) = 1 := by
      simp_rw [fejerKernel_eq_sum hK]
      rw [intervalIntegral.integral_finsetSum (f := fun (k : ℤ) (x : ℝ) => ((1 - |(k : ℝ)| / (K : ℝ) : ℝ) : ℂ) * eChar k x) fun k _ =>
        (continuous_const.mul (eChar_continuous k)).intervalIntegrable 0 1]
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ) := by simp
      rw [Finset.sum_eq_single 0]
      · simp [eChar]
      · intro k _ hk
        rw [intervalIntegral.integral_const_mul]
        set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
        have hc_ne : c ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
            Complex.I_ne_zero) (by exact_mod_cast hk)
        have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t => eChar k t / c) (eChar k x) x := fun x _ =>
          ((hasDerivAt_eChar k x).div_const c).congr_deriv (by simp only [c]; field_simp [hc_ne])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((eChar_continuous k).intervalIntegrable 0 1),
          eChar_eval_one, eChar_eval_zero]; simp
      · intro h; exact absurd h0mem h
    rw [h2] at h1; exact_mod_cast h1
  have fejerKernel_le_tail {K : ℕ} (hK : 1 ≤ K) {δ x : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
      (hx : x ∈ Icc δ (1 - δ)) :
      fejerKernel K x ≤ 1 / (4 * (K : ℝ) * δ ^ 2) := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hgeom : ∀ m : ℕ, (∑ j ∈ Finset.range m, eChar (j : ℤ) x) * (eChar 1 x - 1) = eChar (m : ℤ) x - 1 := by
      intro m; induction m with
      | zero => simp [eChar]
      | succ k ih =>
          rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, eChar_mul_index]; push_cast; ring
    have hsin_eq : ‖eChar 1 x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
      have heq : eChar 1 x - 1 =
          Complex.exp (Complex.I * (Real.pi * x : ℂ)) *
            (2 * Complex.I * (Real.sin (Real.pi * x) : ℂ)) := by
        rw [Complex.ofReal_sin, Complex.sin]; dsimp only [eChar]
        set z : ℂ := Complex.I * ((Real.pi : ℂ) * (x : ℂ))
        have h1 : (2 * ↑Real.pi * Complex.I * (1 : ℤ) * ↑x : ℂ) = z + z := by simp only [z]; push_cast; ring
        have hz_inv : Complex.exp z * Complex.exp (-z) = 1 := by rw [← Complex.exp_add]; simp
        have hsin_z : 2 * Complex.I * ((Complex.exp (-(↑Real.pi * ↑x) * Complex.I) -
              Complex.exp (↑Real.pi * ↑x * Complex.I)) * Complex.I / 2) =
            Complex.exp z - Complex.exp (-z) := by
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          have hneg1 : -(↑Real.pi * ↑x) * Complex.I = -z := by simp only [z]; ring
          have hpos1 : (↑Real.pi * ↑x) * Complex.I = z := by simp only [z]; ring
          rw [hneg1, hpos1]
          calc 2 * Complex.I * ((Complex.exp (-z) - Complex.exp z) * Complex.I / 2)
              = Complex.I ^ 2 * (Complex.exp (-z) - Complex.exp z) := by ring
            _ = Complex.exp z - Complex.exp (-z) := by rw [hI2]; ring
        rw [h1, Complex.exp_add]
        have harg1 : -(↑(Real.pi * x) : ℂ) * Complex.I = -(↑Real.pi * ↑x) * Complex.I := by push_cast; ring
        have harg2 : (↑(Real.pi * x) : ℂ) * Complex.I = ↑Real.pi * ↑x * Complex.I := by push_cast; ring
        rw [harg1, harg2, hsin_z, mul_sub, hz_inv]
      rw [heq, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have : (Complex.I * (↑Real.pi * ↑x) : ℂ).re = 0 := by simp
      rw [this, Real.exp_zero, one_mul]
    have hsin_ge : 2 * δ ≤ Real.sin (Real.pi * x) := by
      have hlo : Real.pi * δ ≤ Real.pi * x := mul_le_mul_of_nonneg_left hx.1 Real.pi_pos.le
      have hhi : Real.pi * x ≤ Real.pi - Real.pi * δ := by
        linarith [mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le]
      have hsin_d : 2 * δ ≤ Real.sin (Real.pi * δ) := by
        have h := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * δ) (by nlinarith [Real.pi_pos])
        calc 2 * δ = (2 / Real.pi) * (Real.pi * δ) := by field_simp [Real.pi_ne_zero]
          _ ≤ Real.sin (Real.pi * δ) := h
      by_cases hhalf : x ≤ 1 / 2
      · exact hsin_d.trans (Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [mul_pos Real.pi_pos hδ]) (by nlinarith [Real.pi_pos]) hlo)
      · rw [← Real.sin_pi_sub (Real.pi * x)]
        exact hsin_d.trans (Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [mul_pos Real.pi_pos hδ]) (by nlinarith [Real.pi_pos]) (by linarith))
    have hden_ge : 4 * δ ≤ ‖eChar 1 x - 1‖ := by
      rw [hsin_eq, abs_of_nonneg (by linarith)]; linarith
    have hnum_le : ‖eChar (K : ℤ) x - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [eChar_norm, norm_one]; norm_num)
    have hsum_le : ‖∑ j ∈ Finset.range K, eChar (j : ℤ) x‖ ≤ 1 / (2 * δ) := by
      have hm := congrArg norm (hgeom K)
      rw [norm_mul] at hm
      rw [le_div_iff₀ (by linarith)]
      nlinarith [norm_nonneg (∑ j ∈ Finset.range K, eChar (j : ℤ) x)]
    unfold fejerKernel
    calc (1 / (K : ℝ)) * ‖∑ j ∈ Finset.range K, eChar (j : ℤ) x‖ ^ 2
        ≤ (1 / (K : ℝ)) * (1 / (2 * δ)) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sq_le_sq' (by linarith [norm_nonneg (∑ j ∈ Finset.range K, eChar (j : ℤ) x)]) hsum_le
      _ = 1 / (4 * (K : ℝ) * δ ^ 2) := by field_simp [hKpos.ne', hδ.ne']; ring
  have fejerKernel_le_deg (K : ℕ) (hK : 1 ≤ K) (u : ℝ) : fejerKernel K u ≤ (K : ℝ) := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hsum : ‖∑ j ∈ Finset.range K, eChar (j : ℤ) u‖ ≤ (K : ℝ) :=
      (norm_sum_le _ _).trans (by simp [eChar_norm])
    calc fejerKernel K u ≤ (1 / (K : ℝ)) * (K : ℝ) ^ 2 := by
          unfold fejerKernel
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sq_le_sq' (by linarith [norm_nonneg (∑ j ∈ Finset.range K, eChar (j : ℤ) u)]) hsum
      _ = (K : ℝ) := by field_simp [hKpos.ne']
  have fejer_conv_eq_trig_poly_complex {K : ℕ} (hK : 1 ≤ K) {B : ℝ} (f : ℝ → ℂ)
      (hf_m : Measurable f) (hf_per : ∀ x : ℝ, f (x + 1) = f x) (hf_bd : ∀ x : ℝ, ‖f x‖ ≤ B) (t : ℝ) :
      ∫ y in (0 : ℝ)..1, f (t - y) * ((fejerKernel K y : ℝ) : ℂ) =
        ∑ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ),
          (((1 - |(k : ℝ)| / (K : ℝ) : ℝ) : ℂ) * fcoeff f k) * eChar k t := by
    have hrw : (fun y : ℝ => f (t - y) * ((fejerKernel K y : ℝ) : ℂ)) =
        fun y => ∑ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ),
          (((1 - |(k : ℝ)| / (K : ℝ) : ℝ) : ℂ) * (f (t - y) * eChar k y)) := by
      funext y; rw [fejerKernel_eq_sum hK, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrw, intervalIntegral.integral_finsetSum fun k _ => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine Integrable.of_bound
        (measurable_const.mul ((hf_m.comp (measurable_const.sub measurable_id)).mul (eChar_continuous k).measurable)).aestronglyMeasurable
        (|1 - |(k : ℝ)| / (K : ℝ)| * B) (Eventually.of_forall fun y => ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, eChar_norm, mul_one]
      exact mul_le_mul_of_nonneg_left (hf_bd _) (abs_nonneg _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, mul_assoc]; congr 1
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ => f u * eChar k (t - u)) t (a := (0 : ℝ)) (b := 1)
    have hrew : (fun y : ℝ => f (t - y) * eChar k y) =
        fun y => f (t - y) * eChar k (t - (t - y)) := funext fun y => by simp
    rw [hrew, hsub]
    have hper_f : Function.Periodic (fun u : ℝ => f u * eChar (-k) u) 1 := fun u => by
      dsimp only; rw [hf_per u, show eChar (-k) (u + 1) = eChar (-k) u by simpa using eChar_add_int (-k) u 1]
    have hfac : ∀ u : ℝ, f u * eChar k (t - u) = (f u * eChar (-k) u) * eChar k t := fun u => by
      rw [sub_eq_add_neg, eChar_add, show eChar k (-u) = eChar (-k) u by simp [eChar]]; ring
    simp_rw [hfac, intervalIntegral.integral_mul_const]; congr 1
    unfold fcoeff
    have hp := hper_f.intervalIntegral_add_eq (t - 1) 0
    simp only [sub_add_cancel, zero_add] at hp
    simpa only [sub_zero] using hp
  have fejer_conv_eq_trig_poly {K : ℕ} (hK : 1 ≤ K) (g : ℝ → ℝ) (hg_cont : Continuous g)
      (hg_per : ∀ x : ℝ, g (x + 1) = g x) (t : ℝ) :
      ∫ y in (0 : ℝ)..1, g (t - y) * fejerKernel K y =
        (∑ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ),
          (((1 - |(k : ℝ)| / (K : ℝ) : ℝ) : ℂ) * fcoeff (fun u => (g u : ℂ)) k) * eChar k t).re := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont.continuousOn (s := Icc (0 : ℝ) 1))
    have hbd : ∀ x : ℝ, ‖(g x : ℂ)‖ ≤ B := fun x => by
      have heq : g x = g (Int.fract x) := by
        have := periodic_add_int hg_per (Int.fract x) ⌊x⌋
        rwa [Int.fract_add_floor] at this
      rw [heq, Complex.norm_real]
      exact hB (Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hC := fejer_conv_eq_trig_poly_complex hK (fun u => (g u : ℂ))
      (Complex.continuous_ofReal.comp hg_cont).measurable (fun x => by simp [hg_per]) hbd t
    have hL : ((∫ y in (0 : ℝ)..1, g (t - y) * fejerKernel K y : ℝ) : ℂ) =
        ∫ y in (0 : ℝ)..1, (g (t - y) : ℂ) * ((fejerKernel K y : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      exact intervalIntegral.integral_congr fun _ _ => Complex.ofReal_mul _ _
    rw [← hL] at hC
    exact congrArg Complex.re hC
  have sum_inv_sq_tail {K : ℕ} (hK : 1 ≤ K) (N : ℕ) :
      ∑ m ∈ Finset.Ioc K N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
    have htel : ∀ M : ℕ, K ≤ M →
        ∑ m ∈ Finset.Ioc K M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (K : ℝ) - 1 / (M : ℝ) := by
      intro M hKM
      induction M with
      | zero => omega
      | succ m ih =>
          by_cases hKm : K ≤ m
          · have heq : Finset.Ioc K (m + 1) = insert (m + 1) (Finset.Ioc K m) := by
              ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            rw [heq, Finset.sum_insert (by simp)]
            have hstep : 1 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
              have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
              have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
              rw [show 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) by
                field_simp [hm.ne', hm1.ne']; push_cast; ring]
              exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
            linarith [ih hKm]
          · have hm : m + 1 = K := by omega
            subst hm; simp
    by_cases hKN : K ≤ N
    · linarith [htel N hKN, show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
    · have : Finset.Ioc K N = ∅ := by ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
      rw [this, Finset.sum_empty]; positivity
  have saw_cos_approx {K : ℕ} (hK : 1 ≤ K) (u : ℝ) :
      |(Int.fract u * (1 - Int.fract u) - 1 / 6) +
          (1 / Real.pi ^ 2) * ∑ m ∈ Finset.Icc 1 (K - 1),
            (1 - (m : ℝ) / (K : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * u) / (m : ℝ) ^ 2)| ≤
        (3 + Real.log (K : ℝ)) / (Real.pi ^ 2 * (K : ℝ)) := by
    let g : ℝ → ℝ := fun t => Int.fract t * (1 - Int.fract t)
    have hg_per : ∀ x : ℝ, g (x + 1) = g x := fun x => by simp [g, Int.fract_add_one]
    have hg_bd : ∀ x : ℝ, |g x| ≤ 1 / 4 := fun x => by
      rw [abs_of_nonneg (mul_nonneg (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x]))]
      nlinarith [sq_nonneg (Int.fract x - 1 / 2)]
    have hg_lip : ∀ x y : ℝ, |g x - g y| ≤ |x - y| := fun x y => by
      have hq : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
          |a * (1 - a) - b * (1 - b)| ≤ |a - b| := fun a b ha hb => by
        rw [show a * (1 - a) - b * (1 - b) = (1 - a - b) * (a - b) by ring, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (abs_le.mpr ⟨by linarith [ha.2, hb.2], by linarith [ha.1, hb.1]⟩)
      set dx := Int.fract (x - y)
      have hgx : g x = g (Int.fract y + dx) := by
        have : x = (Int.fract y + dx) + ((⌊y⌋ + ⌊x - y⌋ : ℤ) : ℝ) := by
          push_cast; dsimp [dx]; linarith [Int.fract_add_floor y, Int.fract_add_floor (x - y)]
        rw [this, periodic_add_int hg_per]
      have hle1 : |g x - g y| ≤ min dx (1 - dx) := by
        rw [hgx, show g y = g (Int.fract y) by simp [g, Int.fract_fract]]
        set b := Int.fract y
        have hb : b ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
        have hd0 : 0 ≤ dx := Int.fract_nonneg _
        have hd1 : dx < 1 := Int.fract_lt_one _
        have hgb_eq : g b = b * (1 - b) := by simp [g, b, Int.fract_fract]
        by_cases hsum : b + dx < 1
        · have hfr : Int.fract (b + dx) = b + dx := Int.fract_eq_self.mpr ⟨by linarith [hb.1], hsum⟩
          have h1 : |g (b + dx) - g b| ≤ dx := by
            rw [show g (b + dx) = (b + dx) * (1 - (b + dx)) by simp [g, hfr], hgb_eq]
            exact (hq (b + dx) b ⟨by linarith [hb.1], hsum.le⟩ hb).trans_eq (by rw [add_sub_cancel_left, abs_of_nonneg hd0])
          have h2 : |g (b + dx) - g b| ≤ 1 - dx := by
            rw [show g (b + dx) = (b + dx) * (1 - (b + dx)) by simp [g, hfr], hgb_eq]
            rw [show (b + dx) * (1 - (b + dx)) - b * (1 - b) = dx * (1 - 2 * b - dx) by ring]
            have hbd1 : |1 - 2 * b - dx| ≤ 1 := abs_le.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩
            by_cases hdx2 : dx ≤ 1 / 2
            · rw [abs_mul, abs_of_nonneg hd0]; exact (mul_le_of_le_one_right hd0 hbd1).trans (by linarith)
            · have : |1 - 2 * b - dx| ≤ 1 - dx := abs_le.mpr ⟨by linarith, by linarith [hb.1]⟩
              rw [abs_mul, abs_of_nonneg hd0]
              calc dx * |1 - 2 * b - dx| ≤ 1 * (1 - dx) := mul_le_mul hd1.le this (abs_nonneg _) zero_le_one
                _ = 1 - dx := one_mul _
          exact le_min h1 h2
        · have hfr : Int.fract (b + dx) = b + dx - 1 := by
            conv_lhs => rw [show b + dx = (b + dx - 1) + ((1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast]
            rw [Int.fract_eq_self]; exact ⟨by linarith [hsum], by linarith [hb.2, hd1]⟩
          have hgbx : g (b + dx) = (b + dx - 1) * (1 - (b + dx - 1)) := by simp [g, hfr]
          rw [hgbx, hgb_eq]
          have h1 : |(b + dx - 1) * (1 - (b + dx - 1)) - b * (1 - b)| ≤ 1 - dx :=
            (hq (b + dx - 1) b ⟨by linarith, by linarith [hb.2]⟩ hb).trans_eq (by
              rw [show b + dx - 1 - b = -(1 - dx) by ring, abs_neg, abs_of_nonneg (by linarith)])
          have h2 : |(b + dx - 1) * (1 - (b + dx - 1)) - b * (1 - b)| ≤ dx := by
            rw [show (b + dx - 1) * (1 - (b + dx - 1)) - b * (1 - b) =
                -(1 - dx) * (2 - 2 * b - dx) by ring, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
            have hbd : |2 - 2 * b - dx| ≤ dx := abs_le.mpr ⟨by linarith [hb.2], by linarith⟩
            calc (1 - dx) * |2 - 2 * b - dx| ≤ 1 * dx := mul_le_mul (by linarith) hbd (abs_nonneg _) zero_le_one
              _ = dx := one_mul _
          exact le_min h2 h1
      refine hle1.trans ?_
      by_cases hxy : 0 ≤ x - y
      · by_cases hlt1 : x - y < 1
        · have : dx = x - y := Int.fract_eq_self.mpr ⟨hxy, hlt1⟩
          exact (min_le_left _ _).trans (by rw [this, abs_of_nonneg hxy])
        · rw [abs_of_nonneg hxy]
          exact (min_le_left _ _).trans (by linarith [Int.fract_lt_one (x - y)])
      · push Not at hxy
        rw [abs_of_neg hxy]
        by_cases hgt : -1 ≤ x - y
        · have : dx = 1 + (x - y) := by
            dsimp [dx]
            conv_lhs => rw [show x - y = (1 + (x - y)) + ((-1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast]
            rw [Int.fract_eq_self]; exact ⟨by linarith [hgt], by linarith [hxy]⟩
          exact (min_le_right _ _).trans (by rw [this]; linarith)
        · exact (min_le_left _ _).trans (by linarith [Int.fract_lt_one (x - y)])
    have hg_cont : Continuous g :=
      (Metric.continuous_iff.mpr fun x ε hε => ⟨ε, hε, fun y hy => (hg_lip y x).trans_lt hy⟩)
    have hfc0 : fcoeff (fun v => (g v : ℂ)) 0 = (1 / 6 : ℂ) := by
      have heq : ∫ v in (0 : ℝ)..1, (g v : ℂ) * eChar (-0) v =
          ((∫ v in (0 : ℝ)..1, v * (1 - v) : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ v : ℝ, v ≠ 1 := by rw [ae_iff]; simp
        filter_upwards [hne] with v hv1 hv
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
        simp [g, Int.fract_eq_self.mpr ⟨hv.1.le, lt_of_le_of_ne hv.2 hv1⟩, eChar]
      dsimp only [fcoeff]; rw [heq]
      have hd : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 3 / 3) (v * (1 - v)) v :=
        fun v _ => ((((hasDerivAt_pow 2 v).div_const 2).sub ((hasDerivAt_pow 3 v).div_const 3))).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun v : ℝ => v * (1 - v)).intervalIntegrable 0 1)]
      norm_num
    have hfck : ∀ k : ℤ, k ≠ 0 → fcoeff (fun v => (g v : ℂ)) k = -((1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
      intro k hk
      set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
      have hc_ne : c ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
          Complex.I_ne_zero) (by exact_mod_cast hk)
      let q : ℝ → ℂ := fun v => ((v * (1 - v) : ℝ) : ℂ)
      let q' : ℝ → ℂ := fun v => ((1 - 2 * v : ℝ) : ℂ)
      have hfq : fcoeff (fun v => (g v : ℂ)) k = fcoeff q k := by
        unfold fcoeff; refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ v : ℝ, v ≠ 1 := by rw [ae_iff]; simp
        filter_upwards [hne] with v hv1 hv
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
        simp [g, q, Int.fract_eq_self.mpr ⟨hv.1.le, lt_of_le_of_ne hv.2 hv1⟩]
      have hq_d : ∀ v ∈ Icc (0 : ℝ) 1, HasDerivAt q (q' v) v := fun v _ => by
        have hr : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * v) v :=
          ((hasDerivAt_id v).mul ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v))).congr_deriv (by dsimp; ring)
        exact hr.ofReal_comp
      rw [hfq, fcoeff_ibp_once (g := q) (g' := q') (by dsimp [q]; norm_num) hq_d (by fun_prop) hk]
      have hI : fcoeff q' k = (2 : ℂ) / c := by
        let F : ℝ → ℂ := fun v => -(q' v * eChar (-k) v / c - 2 * eChar (-k) v / c ^ 2)
        have hF_d : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (q' v * eChar (-k) v) v := fun v _ => by
          have hq'd : HasDerivAt q' (-2 : ℂ) v := by
            have hr : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2 : ℝ) v :=
              ((hasDerivAt_const v (1 : ℝ)).sub ((hasDerivAt_id v).const_mul 2)).congr_deriv (by ring)
            simpa only [Complex.ofReal_neg, Complex.ofReal_ofNat] using hr.ofReal_comp
          have hed : HasDerivAt (eChar (-k)) (-c * eChar (-k) v) v :=
            (hasDerivAt_eChar (-k) v).congr_deriv (by simp only [c]; push_cast; ring)
          refine ((((hq'd.mul hed).div_const c).sub ((hed.const_mul 2).div_const (c ^ 2))).neg).congr_deriv ?_
          field_simp [hc_ne]; ring
        dsimp only [fcoeff]; rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d
          (((by fun_prop : Continuous q').mul (eChar_continuous (-k))).intervalIntegrable 0 1)]
        simp only [F, q', eChar_eval_one, eChar_eval_zero]; norm_num; ring
      rw [hI, show c = 2 * Real.pi * Complex.I * (k : ℂ) from rfl]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast; field_simp [hpi, hkc, Complex.I_ne_zero]
      rw [hI2]; ring
    have hfejer_eq_N : ∀ N : ℕ, 1 ≤ N → ∫ y in (0 : ℝ)..1, g (u - y) * fejerKernel N y =
        1 / 6 - (1 / Real.pi ^ 2) * ∑ m ∈ Finset.Icc 1 (N - 1),
          (1 - (m : ℝ) / (N : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * u) / (m : ℝ) ^ 2) := by
      intro N hN
      rw [fejer_conv_eq_trig_poly hN g hg_cont hg_per u]
      have hpart : Finset.Icc (-((N - 1 : ℕ) : ℤ)) ((N - 1 : ℕ) : ℤ) =
          insert 0 ((Finset.Icc 1 (N - 1)).image (fun m : ℕ => (m : ℤ)) ∪
            (Finset.Icc 1 (N - 1)).image (fun m : ℕ => -(m : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        constructor
        · intro ⟨hlo, hhi⟩
          rcases lt_trichotomy k 0 with h | rfl | h
          · right; right; exact ⟨(-k).toNat, by omega, by omega⟩
          · left; rfl
          · right; left; exact ⟨k.toNat, by omega, by omega⟩
        · rintro (rfl | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega
      have hdisj : Disjoint ((Finset.Icc 1 (N - 1)).image (fun m : ℕ => (m : ℤ)))
          ((Finset.Icc 1 (N - 1)).image (fun m : ℕ => -(m : ℤ))) :=
        Finset.disjoint_left.mpr fun z hz1 hz2 => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz1
          obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hz2
          simp only [Finset.mem_Icc] at ha hb; omega
      have h0not : (0 : ℤ) ∉ (Finset.Icc 1 (N - 1)).image (fun m : ℕ => (m : ℤ)) ∪
          (Finset.Icc 1 (N - 1)).image (fun m : ℕ => -(m : ℤ)) := by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or]
        exact ⟨fun ⟨_, ⟨h1, _⟩, h⟩ => by omega, fun ⟨_, ⟨h1, _⟩, h⟩ => by omega⟩
      rw [hpart, Finset.sum_insert h0not, Finset.sum_union hdisj,
        Finset.sum_image (fun _ _ _ _ h => by exact_mod_cast h),
        Finset.sum_image (fun _ _ _ _ h => by omega), hfc0, eChar_zero, mul_one,
        ← Finset.sum_add_distrib]
      have hpair : ∀ m ∈ Finset.Icc 1 (N - 1),
          (((1 - |((m : ℤ) : ℝ)| / (N : ℝ) : ℝ) : ℂ) * fcoeff (fun v => (g v : ℂ)) (m : ℤ)) * eChar (m : ℤ) u +
          (((1 - |(-(m : ℤ) : ℝ)| / (N : ℝ) : ℝ) : ℂ) * fcoeff (fun v => (g v : ℂ)) (-(m : ℤ))) * eChar (-(m : ℤ)) u =
          -(((1 / Real.pi ^ 2) * ((1 - (m : ℝ) / (N : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * u) / (m : ℝ) ^ 2)) : ℝ) : ℂ) := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        rw [hfck (m : ℤ) (by omega), hfck (-(m : ℤ)) (by omega)]
        simp only [Int.cast_neg, neg_sq, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
        have hcos : eChar (m : ℤ) u + eChar (-(m : ℤ)) u =
            2 * (Real.cos (2 * Real.pi * (m : ℝ) * u) : ℂ) := by
          rw [Complex.ofReal_cos, Complex.cos]
          simp only [eChar, Int.cast_neg, Int.cast_natCast]
          rw [show (2 * ↑Real.pi * Complex.I * ↑m * ↑u : ℂ) = ↑(2 * Real.pi * (m : ℝ) * u) * Complex.I by push_cast; ring,
            show (2 * ↑Real.pi * Complex.I * -↑m * ↑u : ℂ) = -(↑(2 * Real.pi * (m : ℝ) * u) * Complex.I) by push_cast; ring]
          ring
        calc ((1 - (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * -((1 / (2 * Real.pi ^ 2 * (m : ℝ) ^ 2) : ℝ) : ℂ) * eChar (m : ℤ) u +
              ((1 - (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * -((1 / (2 * Real.pi ^ 2 * (m : ℝ) ^ 2) : ℝ) : ℂ) * eChar (-(m : ℤ)) u
            = -(((1 - (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * ((1 / (2 * Real.pi ^ 2 * (m : ℝ) ^ 2) : ℝ) : ℂ)) *
                (eChar (m : ℤ) u + eChar (-(m : ℤ)) u) := by ring
          _ = _ := by rw [hcos]; push_cast; ring
      rw [Finset.sum_congr rfl (fun m hm => by simpa only [Int.cast_neg] using hpair m hm), Finset.sum_neg_distrib]
      rw [← Complex.ofReal_sum]
      simp only [Int.cast_zero, abs_zero, zero_div, sub_zero, Complex.ofReal_one, one_mul,
        show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_neg, ← Complex.ofReal_add,
        Complex.ofReal_re, ← Finset.mul_sum]; ring
    have hfejer_eq := hfejer_eq_N K hK
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hharm : ∑ m ∈ Finset.Icc 1 (K - 1), (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (K : ℝ) := by
      have hlog_step : ∀ m : ℕ, 2 ≤ m → (1 : ℝ) / (m : ℝ) ≤ Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ) := by
        intro m hm
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have hmp : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
        have h := Real.log_le_sub_one_of_pos (div_pos hmp hm_pos)
        rw [Real.log_div hmp.ne' hm_pos.ne'] at h
        have : ((m - 1 : ℕ) : ℝ) / (m : ℝ) - 1 = -(1 / (m : ℝ)) := by
          rw [Nat.cast_sub (by omega : 1 ≤ m)]; field_simp [hm_pos.ne']; push_cast; ring
        linarith
      have htel : ∀ r : ℕ, 1 ≤ r → ∑ m ∈ Finset.Icc 1 r, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (r : ℝ) := by
        intro r hr; induction r with
        | zero => omega
        | succ k ih =>
            by_cases hk1 : 1 ≤ k
            · have heq : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [heq, Finset.sum_insert (by simp)]
              have hs := hlog_step (k + 1) (by omega); simp only [Nat.add_sub_cancel] at hs
              linarith [ih hk1]
            · have hk0 : k = 0 := by omega
              subst hk0; simp
      by_cases hK2 : 2 ≤ K
      · exact (htel (K - 1) (by omega)).trans (by
          have hpos1 : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K - 1)
          have hle1 : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : K - 1 ≤ K)
          linarith [Real.log_le_log hpos1 hle1])
      · have hK1' : K = 1 := by omega
        subst hK1'; simp
    have hlog : ∀ M : ℕ, K ≤ M →
        |(∫ y in (0 : ℝ)..1, g (u - y) * fejerKernel M y) -
          (∫ y in (0 : ℝ)..1, g (u - y) * fejerKernel K y)| ≤
        (3 + Real.log (K : ℝ)) / (Real.pi ^ 2 * (K : ℝ)) := by
      intro M hKM
      have hM1 : 1 ≤ M := hK.trans hKM
      have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
      rw [hfejer_eq_N M hM1, hfejer_eq]
      have hrew : (1 / 6 - (1 / Real.pi ^ 2) * ∑ m ∈ Finset.Icc 1 (M - 1),
            (1 - (m : ℝ) / (M : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * u) / (m : ℝ) ^ 2)) -
          (1 / 6 - (1 / Real.pi ^ 2) * ∑ m ∈ Finset.Icc 1 (K - 1),
            (1 - (m : ℝ) / (K : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * u) / (m : ℝ) ^ 2)) =
          -(1 / Real.pi ^ 2) * ((∑ m ∈ Finset.Icc 1 (K - 1),
              ((m : ℝ) / (K : ℝ) - (m : ℝ) / (M : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * u) / (m : ℝ) ^ 2)) +
            ∑ m ∈ Finset.Icc K (M - 1),
              (1 - (m : ℝ) / (M : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * u) / (m : ℝ) ^ 2)) := by
        have hsplit : Finset.Icc 1 (M - 1) = Finset.Icc 1 (K - 1) ∪ Finset.Icc K (M - 1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (K - 1)) (Finset.Icc K (M - 1)) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 => by simp only [Finset.mem_Icc] at hx1 hx2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hd : ∑ m ∈ Finset.Icc 1 (K - 1),
              (1 - (m : ℝ) / (M : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * u) / (m : ℝ) ^ 2) -
            ∑ m ∈ Finset.Icc 1 (K - 1),
              (1 - (m : ℝ) / (K : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * u) / (m : ℝ) ^ 2) =
            ∑ m ∈ Finset.Icc 1 (K - 1),
              ((m : ℝ) / (K : ℝ) - (m : ℝ) / (M : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * u) / (m : ℝ) ^ 2) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        linear_combination -(1 / Real.pi ^ 2) * hd
      rw [hrew, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi ^ 2)]
      have hs1 : |∑ m ∈ Finset.Icc 1 (K - 1),
          ((m : ℝ) / (K : ℝ) - (m : ℝ) / (M : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * u) / (m : ℝ) ^ 2)| ≤
          (1 + Real.log (K : ℝ)) / (K : ℝ) := by
        calc _ ≤ ∑ m ∈ Finset.Icc 1 (K - 1),
                |((m : ℝ) / (K : ℝ) - (m : ℝ) / (M : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * u) / (m : ℝ) ^ 2)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ Finset.Icc 1 (K - 1), (1 / (K : ℝ)) * (1 / (m : ℝ)) :=
              Finset.sum_le_sum fun m hm => by
                have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
                have hnn : 0 ≤ (m : ℝ) / (K : ℝ) - (m : ℝ) / (M : ℝ) := by
                  have : (K : ℝ) ≤ M := by exact_mod_cast hKM
                  exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by linarith) hKpos this)
                rw [abs_mul, abs_div, abs_of_nonneg hnn, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) ^ 2)]
                calc ((m : ℝ) / (K : ℝ) - (m : ℝ) / (M : ℝ)) * (|Real.cos (2 * Real.pi * (m : ℝ) * u)| / (m : ℝ) ^ 2)
                    ≤ ((m : ℝ) / (K : ℝ)) * (1 / (m : ℝ) ^ 2) :=
                      mul_le_mul (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) m) hMpos.le])
                        (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity))
                        (by positivity) (by positivity)
                  _ = (1 / (K : ℝ)) * (1 / (m : ℝ)) := by field_simp [hKpos.ne', (by linarith : (m : ℝ) ≠ 0)]
          _ = (1 / (K : ℝ)) * ∑ m ∈ Finset.Icc 1 (K - 1), (1 / (m : ℝ)) := (Finset.mul_sum _ _ _).symm
          _ ≤ (1 / (K : ℝ)) * (1 + Real.log (K : ℝ)) := mul_le_mul_of_nonneg_left hharm (by positivity)
          _ = (1 + Real.log (K : ℝ)) / (K : ℝ) := by ring
      have hs2 : |∑ m ∈ Finset.Icc K (M - 1),
          (1 - (m : ℝ) / (M : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * u) / (m : ℝ) ^ 2)| ≤ 2 / (K : ℝ) := by
        calc _ ≤ ∑ m ∈ Finset.Icc K (M - 1),
                |(1 - (m : ℝ) / (M : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * u) / (m : ℝ) ^ 2)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ Finset.Icc K (M - 1), (1 : ℝ) / (m : ℝ) ^ 2 :=
              Finset.sum_le_sum fun m hm => by
                have hmb := Finset.mem_Icc.mp hm
                have hm_hi : (m : ℝ) ≤ M := by exact_mod_cast (by omega : m ≤ M)
                have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
                have hnn : 0 ≤ 1 - (m : ℝ) / (M : ℝ) := sub_nonneg.mpr ((div_le_one hMpos).mpr hm_hi)
                rw [abs_mul, abs_div, abs_of_nonneg hnn, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) ^ 2)]
                calc (1 - (m : ℝ) / (M : ℝ)) * (|Real.cos (2 * Real.pi * (m : ℝ) * u)| / (m : ℝ) ^ 2)
                    ≤ 1 * (1 / (m : ℝ) ^ 2) :=
                      mul_le_mul (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) m) hMpos.le])
                        (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity))
                        (by positivity) zero_le_one
                  _ = 1 / (m : ℝ) ^ 2 := one_mul _
          _ ≤ 1 / (K : ℝ) ^ 2 + ∑ m ∈ Finset.Ioc K (M - 1), (1 : ℝ) / (m : ℝ) ^ 2 := by
              by_cases hKM1 : K ≤ M - 1
              · have heq : Finset.Icc K (M - 1) = insert K (Finset.Ioc K (M - 1)) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
                rw [heq, Finset.sum_insert (by simp)]
              · have heq : Finset.Icc K (M - 1) = ∅ := by
                  ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
                rw [heq, Finset.sum_empty]
                positivity
          _ ≤ 1 / (K : ℝ) ^ 2 + 1 / (K : ℝ) := by linarith [sum_inv_sq_tail hK (M - 1)]
          _ ≤ 2 / (K : ℝ) := by
              have h1K : 1 / (K : ℝ) ^ 2 ≤ 1 / (K : ℝ) :=
                one_div_le_one_div_of_le hKpos (by
                  have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK
                  calc (K : ℝ) = (K : ℝ) * 1 := (mul_one _).symm
                    _ ≤ (K : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_left hK1' hKpos.le
                    _ = (K : ℝ) ^ 2 := (sq _).symm)
              rw [show (2 : ℝ) / (K : ℝ) = 1 / (K : ℝ) + 1 / (K : ℝ) by ring]; linarith
      have htri := (abs_add_le _ _).trans (add_le_add hs1 hs2)
      calc (1 / Real.pi ^ 2) * _ ≤ (1 / Real.pi ^ 2) * ((1 + Real.log (K : ℝ)) / (K : ℝ) + 2 / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (3 + Real.log (K : ℝ)) / (Real.pi ^ 2 * (K : ℝ)) := by field_simp [Real.pi_ne_zero, hKpos.ne']; ring
    have hconv : Tendsto (fun M : ℕ => ∫ y in (0 : ℝ)..1, g (u - y) * fejerKernel M y) atTop (𝓝 (g u)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      set δ : ℝ := min (1 / 4) (ε / 2)
      have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
      have hδ2 : δ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
      obtain ⟨M0, hM0⟩ := exists_nat_gt (1 / (4 * ε * δ ^ 2) + 1)
      refine ⟨max 1 M0, fun M hM => ?_⟩
      have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
      have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
      have hMgt : 1 / (4 * ε * δ ^ 2) < (M : ℝ) :=
        by linarith [hM0, show (M0 : ℝ) ≤ M by exact_mod_cast (le_max_right 1 M0).trans hM]
      have hFK_c := fejerKernel_continuous M
      have hi_g : ∀ a b : ℝ, IntervalIntegrable (fun y => (g (u - y) - g u) * fejerKernel M y) volume a b :=
        fun a b => (((hg_cont.comp (continuous_const.sub continuous_id)).sub continuous_const).mul hFK_c).intervalIntegrable a b
      have hsub : (∫ y in (0 : ℝ)..1, g (u - y) * fejerKernel M y) - g u =
          ∫ y in (0 : ℝ)..1, (g (u - y) - g u) * fejerKernel M y := by
        have hgu : g u = ∫ y in (0 : ℝ)..1, g u * fejerKernel M y := by
          rw [intervalIntegral.integral_const_mul, fejerKernel_integral hM1, mul_one]
        conv_lhs => arg 2; rw [hgu]
        have hi1 : IntervalIntegrable (fun y => g (u - y) * fejerKernel M y) volume 0 1 :=
          ((hg_cont.comp (continuous_const.sub continuous_id)).mul hFK_c).intervalIntegrable 0 1
        have hi2 : IntervalIntegrable (fun y => g u * fejerKernel M y) volume 0 1 :=
          (hFK_c.intervalIntegrable 0 1).const_mul _
        rw [← intervalIntegral.integral_sub hi1 hi2]
        exact intervalIntegral.integral_congr fun _ _ => by ring
      rw [Real.dist_eq, hsub]
      calc |∫ y in (0 : ℝ)..1, (g (u - y) - g u) * fejerKernel M y|
          ≤ ∫ y in (0 : ℝ)..1, |(g (u - y) - g u) * fejerKernel M y| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ = (∫ y in (0 : ℝ)..δ, |(g (u - y) - g u) * fejerKernel M y|) +
            (∫ y in δ..(1 - δ), |(g (u - y) - g u) * fejerKernel M y|) +
            (∫ y in (1 - δ)..1, |(g (u - y) - g u) * fejerKernel M y|) := by
            have ha := (intervalIntegral.integral_add_adjacent_intervals (hi_g 0 δ).abs (hi_g δ (1 - δ)).abs).symm
            have hb := (intervalIntegral.integral_add_adjacent_intervals ((hi_g 0 δ).abs.trans (hi_g δ (1 - δ)).abs) (hi_g (1 - δ) 1).abs).symm
            linarith
        _ ≤ (∫ y in (0 : ℝ)..δ, (ε / 2) * fejerKernel M y) +
            (∫ _y in δ..(1 - δ), (1 / 2) * (1 / (4 * (M : ℝ) * δ ^ 2))) +
            (∫ y in (1 - δ)..1, (ε / 2) * fejerKernel M y) := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact intervalIntegral.integral_mono_on hδ.le (hi_g 0 δ).abs (hFK_c.intervalIntegrable 0 δ |>.const_mul _) fun y hy => by
                rw [abs_mul, abs_of_nonneg (fejerKernel_nonneg M y)]
                exact mul_le_mul_of_nonneg_right ((hg_lip _ _).trans (by
                  rw [show u - y - u = -y by ring, abs_neg, abs_of_nonneg hy.1]
                  exact hy.2.trans (min_le_right _ _))) (fejerKernel_nonneg M y)
            · exact intervalIntegral.integral_mono_on (by linarith) (hi_g δ (1 - δ)).abs intervalIntegrable_const fun y hy => by
                rw [abs_mul, abs_of_nonneg (fejerKernel_nonneg M y)]
                exact mul_le_mul ((abs_sub _ _).trans (by linarith [hg_bd (u - y), hg_bd u]))
                  (fejerKernel_le_tail hM1 hδ hδ2 hy) (fejerKernel_nonneg M y) (by norm_num)
            · exact intervalIntegral.integral_mono_on (by linarith) (hi_g (1 - δ) 1).abs (hFK_c.intervalIntegrable (1 - δ) 1 |>.const_mul _) fun y hy => by
                rw [abs_mul, abs_of_nonneg (fejerKernel_nonneg M y)]
                have hg1 : g (u - y) = g (u + (1 - y)) := by
                  have := hg_per (u - y); rw [show u - y + 1 = u + (1 - y) by ring] at this; exact this.symm
                rw [hg1]
                exact mul_le_mul_of_nonneg_right ((hg_lip _ _).trans (by
                  rw [show u + (1 - y) - u = 1 - y by ring, abs_of_nonneg (by linarith [hy.2])]
                  exact (by linarith [hy.1] : 1 - y ≤ δ).trans (min_le_right _ _))) (fejerKernel_nonneg M y)
        _ ≤ (ε / 2) * 1 + 1 * (1 / (8 * (M : ℝ) * δ ^ 2)) := by
            have hs1 : (∫ y in (0 : ℝ)..δ, (ε / 2) * fejerKernel M y) +
                (∫ y in (1 - δ)..1, (ε / 2) * fejerKernel M y) ≤ (ε / 2) * 1 := by
              have hmid : 0 ≤ ∫ y in δ..(1 - δ), (ε / 2) * fejerKernel M y :=
                intervalIntegral.integral_nonneg (by linarith) fun y _ => by have := fejerKernel_nonneg M y; positivity
              have hf1 := (intervalIntegral.integral_add_adjacent_intervals
                (hFK_c.intervalIntegrable (μ := volume) 0 δ |>.const_mul (ε / 2))
                (hFK_c.intervalIntegrable (μ := volume) δ (1 - δ) |>.const_mul (ε / 2))).symm
              have hf2 := (intervalIntegral.integral_add_adjacent_intervals
                ((hFK_c.intervalIntegrable (μ := volume) 0 δ |>.const_mul (ε / 2)).trans (hFK_c.intervalIntegrable (μ := volume) δ (1 - δ) |>.const_mul (ε / 2)))
                (hFK_c.intervalIntegrable (μ := volume) (1 - δ) 1 |>.const_mul (ε / 2))).symm
              rw [intervalIntegral.integral_const_mul, fejerKernel_integral hM1] at hf2
              linarith
            have hs2 : ∫ _y in δ..(1 - δ), (1 / 2) * (1 / (4 * (M : ℝ) * δ ^ 2)) ≤ 1 * (1 / (8 * (M : ℝ) * δ ^ 2)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              have h1 : (1 - δ - δ) ≤ 1 := by linarith
              calc (1 - δ - δ) * ((1 / 2) * (1 / (4 * (M : ℝ) * δ ^ 2)))
                  ≤ 1 * ((1 / 2) * (1 / (4 * (M : ℝ) * δ ^ 2))) :=
                    mul_le_mul_of_nonneg_right h1 (by positivity)
                _ = 1 * (1 / (8 * (M : ℝ) * δ ^ 2)) := by ring
            linarith
        _ < ε := by
            have h1 : (1 / (8 * (M : ℝ) * δ ^ 2)) < ε / 2 := by
              have h2 := (div_lt_iff₀ (by positivity : 0 < 4 * ε * δ ^ 2)).mp hMgt
              rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
              nlinarith
            linarith
    have hlim : Tendsto (fun M : ℕ => |(∫ y in (0 : ℝ)..1, g (u - y) * fejerKernel M y) -
        (∫ y in (0 : ℝ)..1, g (u - y) * fejerKernel K y)|) atTop
        (𝓝 |g u - ∫ y in (0 : ℝ)..1, g (u - y) * fejerKernel K y|) :=
      (hconv.sub tendsto_const_nhds).abs
    have hle_lim := le_of_tendsto hlim (eventually_atTop.mpr ⟨K, hlog⟩)
    rw [hfejer_eq] at hle_lim
    refine (le_of_eq ?_).trans hle_lim
    congr 1; simp only [g]; ring
  have periodicBump_bounds (δ t : ℝ) : 0 ≤ periodicBump δ t ∧ periodicBump δ t ≤ 1 := by
    unfold periodicBump; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have periodicBump_per (δ x : ℝ) : periodicBump δ (x + 1) = periodicBump δ x := by
    simp [periodicBump, Int.fract_add_one]
  have periodicBump_eq_one {δ t : ℝ} (hδ : 0 < δ) (hd : min (Int.fract t) (1 - Int.fract t) ≤ δ) :
      periodicBump δ t = 1 := by
    unfold periodicBump
    rw [min_eq_left (by rw [le_div_iff₀ hδ]; linarith), max_eq_right zero_le_one]
  have periodicBump_eq_zero {δ t : ℝ} (hδ : 0 < δ) (hd : 2 * δ ≤ min (Int.fract t) (1 - Int.fract t)) :
      periodicBump δ t = 0 := by
    unfold periodicBump
    have h1 : (2 * δ - min (Int.fract t) (1 - Int.fract t)) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]
  have dist_int_of_le {t : ℝ} {δ : ℝ} (h : min (Int.fract t) (1 - Int.fract t) ≤ δ) :
      ∃ m : ℤ, |t - m| ≤ δ := by
    rcases le_total (Int.fract t) (1 - Int.fract t) with hle | hle
    · refine ⟨⌊t⌋, ?_⟩; rw [min_eq_left hle] at h
      rw [show t - (⌊t⌋ : ℝ) = Int.fract t by linarith [Int.fract_add_floor t], abs_of_nonneg (Int.fract_nonneg t)]
      exact h
    · refine ⟨⌊t⌋ + 1, ?_⟩; rw [min_eq_right hle] at h; push_cast
      rw [show t - ((⌊t⌋ : ℝ) + 1) = -(1 - Int.fract t) by linarith [Int.fract_add_floor t],
        abs_neg, abs_of_nonneg (by linarith [Int.fract_lt_one t])]
      exact h
  have le_of_dist_int {t : ℝ} {δ : ℝ} {m : ℤ} (hδ : δ < 1) (h : |t - m| ≤ δ) :
      min (Int.fract t) (1 - Int.fract t) ≤ δ := by
    set r := t - (m : ℝ)
    by_cases hr : 0 ≤ r
    · have hfr : Int.fract t = r := by
        rw [show t = r + (m : ℝ) by ring, Int.fract_add_intCast,
          Int.fract_eq_self.mpr ⟨hr, by linarith [(abs_le.mp h).2]⟩]
      exact (min_le_left _ _).trans (by rw [hfr]; exact (abs_le.mp h).2)
    · push Not at hr
      have hfr : Int.fract t = 1 + r := by
        rw [show t = (1 + r) + ((m - 1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast,
          Int.fract_eq_self.mpr ⟨by linarith [(abs_le.mp h).1], by linarith⟩]
      exact (min_le_right _ _).trans (by rw [hfr]; linarith [(abs_le.mp h).1])
  have periodicBump_continuous {δ : ℝ} (hδ : 0 < δ) : Continuous (periodicBump δ) := by
    by_cases hδ1 : δ < 1
    · refine continuous_iff_continuousAt.mpr fun t => ?_
      by_cases hi : Int.fract t = 0
      · have hev : periodicBump δ =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ) fun s hs => by
            apply periodicBump_eq_one hδ
            have hfl : t = (⌊t⌋ : ℝ) := by linarith [Int.fract_add_floor t]
            have hst : |s - (⌊t⌋ : ℝ)| ≤ δ := by
              rw [← hfl]; exact (by simpa [Real.dist_eq] using hs : |s - t| < δ).le
            exact le_of_dist_int hδ1 hst
        exact continuousAt_const.congr hev.symm
      · have hfr : ContinuousAt Int.fract t := by
          have hev : (fun s : ℝ => s - (⌊t⌋ : ℝ)) =ᶠ[𝓝 t] Int.fract :=
            Filter.eventually_of_mem (Ioo_mem_nhds (by linarith [Int.fract_add_floor t, lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm hi)] : (⌊t⌋ : ℝ) < t)
              (by linarith [Int.fract_add_floor t, Int.fract_lt_one t] : t < (⌊t⌋ : ℝ) + 1)) fun s hs => by
              dsimp only; symm
              conv_lhs => rw [show s = (s - (⌊t⌋ : ℝ)) + (⌊t⌋ : ℝ) by ring, Int.fract_add_intCast]
              rw [Int.fract_eq_self]
              exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
          exact (continuousAt_id.sub continuousAt_const).congr hev
        exact continuousAt_const.max (continuousAt_const.min
          ((continuousAt_const.sub (hfr.min (continuousAt_const.sub hfr))).div_const δ))
    · have hconst : periodicBump δ = fun _ => 1 := funext fun t =>
        periodicBump_eq_one hδ ((min_le_left _ _).trans (by linarith [Int.fract_lt_one t]))
      rw [hconst]; exact continuous_const
  have periodicBump_integral {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) :
      ∫ t in (0 : ℝ)..1, periodicBump δ t = 3 * δ := by
    have hi : ∀ a b : ℝ, IntervalIntegrable (periodicBump δ) volume a b :=
      fun a b => (periodicBump_continuous hδ).intervalIntegrable a b
    have hsplit : ∫ t in (0 : ℝ)..1, periodicBump δ t =
        (∫ t in (0 : ℝ)..δ, periodicBump δ t) +
        (∫ t in δ..(2 * δ), periodicBump δ t) +
        (∫ t in (2 * δ)..(1 - 2 * δ), periodicBump δ t) +
        (∫ t in (1 - 2 * δ)..(1 - δ), periodicBump δ t) +
        (∫ t in (1 - δ)..1, periodicBump δ t) := by
      have h1 := (intervalIntegral.integral_add_adjacent_intervals (hi 0 δ) (hi δ (2 * δ))).symm
      have h2 := (intervalIntegral.integral_add_adjacent_intervals ((hi 0 δ).trans (hi δ (2 * δ))) (hi (2 * δ) (1 - 2 * δ))).symm
      have h3 := (intervalIntegral.integral_add_adjacent_intervals (((hi 0 δ).trans (hi δ (2 * δ))).trans (hi (2 * δ) (1 - 2 * δ))) (hi (1 - 2 * δ) (1 - δ))).symm
      have h4 := (intervalIntegral.integral_add_adjacent_intervals ((((hi 0 δ).trans (hi δ (2 * δ))).trans (hi (2 * δ) (1 - 2 * δ))).trans (hi (1 - 2 * δ) (1 - δ))) (hi (1 - δ) 1)).symm
      linarith
    have h1 : ∫ t in (0 : ℝ)..δ, periodicBump δ t = δ := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => 1) (by
        filter_upwards with t ht
        rw [Set.uIoc_of_le hδ.le] at ht
        exact periodicBump_eq_one hδ ((min_le_left _ _).trans (by
          rw [Int.fract_eq_self.mpr ⟨ht.1.le, by linarith [ht.2]⟩]; exact ht.2)))]; simp
    have h5 : ∫ t in (1 - δ)..1, periodicBump δ t = δ := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => 1) (by
        filter_upwards with t ht
        rw [Set.uIoc_of_le (by linarith : 1 - δ ≤ 1)] at ht
        by_cases ht1 : t = 1
        · subst ht1; exact periodicBump_eq_one hδ (by simp [hδ.le])
        · exact periodicBump_eq_one hδ ((min_le_right _ _).trans (by
            rw [Int.fract_eq_self.mpr ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 ht1⟩]; linarith [ht.1])))]; simp
    have h3 : ∫ t in (2 * δ)..(1 - 2 * δ), periodicBump δ t = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => 0) (by
        filter_upwards with t ht
        rw [Set.uIoc_of_le (by linarith : 2 * δ ≤ 1 - 2 * δ)] at ht
        exact periodicBump_eq_zero hδ (by
          rw [Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩]
          exact le_min ht.1.le (by linarith [ht.2])))]; simp
    have h2 : ∫ t in δ..(2 * δ), periodicBump δ t = δ / 2 := by
      rw [intervalIntegral.integral_congr_ae (g := fun t => (2 * δ - t) / δ) (by
        filter_upwards with t ht
        rw [Set.uIoc_of_le (by linarith : δ ≤ 2 * δ)] at ht
        unfold periodicBump
        rw [Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          min_eq_left (by linarith [ht.2] : t ≤ 1 - t),
          min_eq_right ((div_le_one hδ).mpr (by linarith [ht.1])),
          max_eq_right (div_nonneg (by linarith [ht.2]) hδ.le)])]
      have hd : ∀ t ∈ Set.uIcc δ (2 * δ), HasDerivAt (fun x => (2 * δ * x - x ^ 2 / 2) / δ) ((2 * δ - t) / δ) t :=
        fun t _ => ((((hasDerivAt_id t).const_mul (2 * δ)).sub ((hasDerivAt_pow 2 t).div_const 2)).div_const δ).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun t => (2 * δ - t) / δ).intervalIntegrable _ _)]
      field_simp [hδ.ne']; ring
    have h4 : ∫ t in (1 - 2 * δ)..(1 - δ), periodicBump δ t = δ / 2 := by
      rw [intervalIntegral.integral_congr_ae (g := fun t => (t - (1 - 2 * δ)) / δ) (by
        filter_upwards with t ht
        rw [Set.uIoc_of_le (by linarith : 1 - 2 * δ ≤ 1 - δ)] at ht
        have heq : periodicBump δ t = (t - (1 - 2 * δ)) / δ := by
          unfold periodicBump
          rw [Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩,
            min_eq_right (by linarith [ht.1] : 1 - t ≤ t),
            min_eq_right ((div_le_one hδ).mpr (by linarith [ht.2])),
            max_eq_right (div_nonneg (by linarith [ht.1]) hδ.le)]; ring
        exact heq)]
      have hd : ∀ t ∈ Set.uIcc (1 - 2 * δ) (1 - δ), HasDerivAt (fun x => (x ^ 2 / 2 - (1 - 2 * δ) * x) / δ) ((t - (1 - 2 * δ)) / δ) t :=
        fun t _ => ((((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_id t).const_mul (1 - 2 * δ))).div_const δ).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun t => (t - (1 - 2 * δ)) / δ).intervalIntegrable _ _)]
      field_simp [hδ.ne']; ring
    linarith
  have bump_trig_upper {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ < 1 / 8) :
      ∃ (K : ℕ) (c : ℤ → ℂ),
        1 ≤ K ∧ c 0 = ((12 * δ : ℝ) : ℂ) ∧
        (∀ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ), ‖c k‖ ≤ 2) ∧
        (∀ t : ℝ, 0 ≤ (∑ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ), c k * eChar k t).re) ∧
        (∀ t : ℝ, min (Int.fract t) (1 - Int.fract t) ≤ δ →
          1 ≤ (∑ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ), c k * eChar k t).re) := by
    set K : ℕ := Nat.ceil (1 / (2 * δ ^ 2)) + 1
    have hK1 : 1 ≤ K := by omega
    have hK_ge : 1 / (2 * δ ^ 2) ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    let g : ℝ → ℝ := periodicBump (2 * δ)
    let c : ℤ → ℂ := fun k => (2 : ℂ) * (((1 - |(k : ℝ)| / (K : ℝ) : ℝ) : ℂ) * fcoeff (fun u => (g u : ℂ)) k)
    have hg_cont : Continuous g := periodicBump_continuous (by linarith)
    have hsum_eq : ∀ t : ℝ, (∑ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ), c k * eChar k t).re =
        2 * ∫ y in (0 : ℝ)..1, g (t - y) * fejerKernel K y := fun t => by
      rw [fejer_conv_eq_trig_poly hK1 g hg_cont (periodicBump_per _) t]
      have : ∑ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ), c k * eChar k t =
          (2 : ℂ) * ∑ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ),
            (((1 - |(k : ℝ)| / (K : ℝ) : ℝ) : ℂ) * fcoeff (fun u => (g u : ℂ)) k) * eChar k t := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp only [c]; ring
      rw [this]; simp
    refine ⟨K, c, hK1, ?_, ?_, ?_, ?_⟩
    · simp only [c, Int.cast_zero, abs_zero, zero_div, sub_zero, Complex.ofReal_one, one_mul,
        fcoeff, neg_zero, eChar_zero, mul_one]
      rw [intervalIntegral.integral_ofReal, periodicBump_integral (by linarith) (by linarith)]
      push_cast; ring
    · intro k hk
      simp only [c, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      have hk_le : |(k : ℝ)| ≤ K := by
        simp only [Finset.mem_Icc] at hk
        rw [abs_le]; exact ⟨by exact_mod_cast (by omega : -(K : ℤ) ≤ k), by exact_mod_cast (by omega : k ≤ (K : ℤ))⟩
      have h1 : |1 - |(k : ℝ)| / (K : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one (by exact_mod_cast hK1)).mpr hk_le))]
        linarith [div_nonneg (abs_nonneg (k : ℝ)) (Nat.cast_nonneg (α := ℝ) K)]
      have h2 : ‖fcoeff (fun u => (g u : ℂ)) k‖ ≤ 1 :=
        fcoeff_norm_le (fun u _ => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (periodicBump_bounds _ _).1]
          exact (periodicBump_bounds _ _).2) k
      have h12 : |1 - |(k : ℝ)| / (K : ℝ)| * ‖fcoeff (fun u => (g u : ℂ)) k‖ ≤ 1 :=
        mul_le_one₀ h1 (norm_nonneg _) h2
      linarith
    · intro t; rw [hsum_eq]
      exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) fun y _ =>
        mul_nonneg (periodicBump_bounds _ _).1 (fejerKernel_nonneg K y))
    · intro t hdt; rw [hsum_eq]
      have hFK_c := fejerKernel_continuous K
      have hi : ∀ a b : ℝ, IntervalIntegrable (fun y => g (t - y) * fejerKernel K y) volume a b :=
        fun a b => ((hg_cont.comp (continuous_const.sub continuous_id)).mul hFK_c).intervalIntegrable a b
      have htail_le : ∫ y in δ..(1 - δ), fejerKernel K y ≤ 1 / 2 := by
        calc ∫ y in δ..(1 - δ), fejerKernel K y
            ≤ ∫ _y in δ..(1 - δ), (1 / (4 * (K : ℝ) * δ ^ 2)) :=
              intervalIntegral.integral_mono_on (by linarith) (hFK_c.intervalIntegrable _ _)
                intervalIntegrable_const fun y hy => fejerKernel_le_tail hK1 hδ (by linarith) hy
          _ = (1 - 2 * δ) * (1 / (4 * (K : ℝ) * δ ^ 2)) := by simp; ring
          _ ≤ 1 * (1 / (4 * (K : ℝ) * δ ^ 2)) := by gcongr; linarith
          _ ≤ 1 / 2 := by
              rw [one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [(div_le_iff₀ (by positivity : 0 < 2 * δ ^ 2)).mp hK_ge]
      have hmid_nn : 0 ≤ ∫ y in δ..(1 - δ), g (t - y) * fejerKernel K y :=
        intervalIntegral.integral_nonneg (by linarith) fun y _ =>
          mul_nonneg (periodicBump_bounds _ _).1 (fejerKernel_nonneg K y)
      have hg_one : ∀ y : ℝ, min (Int.fract y) (1 - Int.fract y) ≤ δ → g (t - y) = 1 := fun y hdy => by
        obtain ⟨m, hm⟩ := dist_int_of_le hdt
        obtain ⟨n, hn⟩ := dist_int_of_le hdy
        have hd2 : |(t - y) - ((m - n : ℤ) : ℝ)| ≤ 2 * δ := by
          push_cast; rw [show (t - y) - (m - n) = (t - m) - (y - n) by ring]
          exact (abs_sub _ _).trans (by linarith)
        exact periodicBump_eq_one (by linarith) (le_of_dist_int (by linarith) hd2)
      have hl_eq : ∫ y in (0 : ℝ)..δ, g (t - y) * fejerKernel K y = ∫ y in (0 : ℝ)..δ, fejerKernel K y :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards with y hy; rw [Set.uIoc_of_le hδ.le] at hy
          rw [hg_one y ((min_le_left _ _).trans (by rw [Int.fract_eq_self.mpr ⟨hy.1.le, by linarith [hy.2]⟩]; exact hy.2)), one_mul])
      have hr_eq : ∫ y in (1 - δ)..1, g (t - y) * fejerKernel K y = ∫ y in (1 - δ)..1, fejerKernel K y :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards with y hy; rw [Set.uIoc_of_le (by linarith : 1 - δ ≤ 1)] at hy
          by_cases hy1 : y = 1
          · subst hy1; rw [hg_one 1 (by simp [hδ.le]), one_mul]
          · rw [hg_one y ((min_le_right _ _).trans (by
              rw [Int.fract_eq_self.mpr ⟨by linarith [hy.1], lt_of_le_of_ne hy.2 hy1⟩]; linarith [hy.1])), one_mul])
      have hsp1 := (intervalIntegral.integral_add_adjacent_intervals (hi 0 δ) (hi δ (1 - δ))).symm
      have hsp2 := (intervalIntegral.integral_add_adjacent_intervals ((hi 0 δ).trans (hi δ (1 - δ))) (hi (1 - δ) 1)).symm
      have hfsp1 := (intervalIntegral.integral_add_adjacent_intervals (hFK_c.intervalIntegrable (μ := volume) 0 δ) (hFK_c.intervalIntegrable (μ := volume) δ (1 - δ))).symm
      have hfsp2 := (intervalIntegral.integral_add_adjacent_intervals ((hFK_c.intervalIntegrable (μ := volume) 0 δ).trans (hFK_c.intervalIntegrable (μ := volume) δ (1 - δ))) (hFK_c.intervalIntegrable (μ := volume) (1 - δ) 1)).symm
      linarith [fejerKernel_integral hK1]
  have reset_trig_lower :
      ∃ (K : ℕ) (c : ℤ → ℂ),
        K = 2000 ∧ c 0 = ((3 / 10 : ℝ) : ℂ) ∧
        (∀ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ), ‖c k‖ ≤ 1) ∧
        (∀ t : ℝ, (1 : ℝ) - (if Int.fract t ∈ Icc (4 / 10 : ℝ) (9 / 10) then 1 else 0) ≤
          (21 / 20 : ℝ) - (∑ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ), c k * eChar k t).re) := by
    let K : ℕ := 2000
    have hK1 : 1 ≤ K := by norm_num [K]
    let g : ℝ → ℝ := fun u => periodicBump (1 / 10) (u - 13 / 20)
    let c : ℤ → ℂ := fun k => (((1 - |(k : ℝ)| / (K : ℝ) : ℝ) : ℂ) * fcoeff (fun u => (g u : ℂ)) k)
    have hg_per : ∀ x : ℝ, g (x + 1) = g x := fun x => by
      dsimp [g]; rw [show x + 1 - 13 / 20 = (x - 13 / 20) + 1 by ring, periodicBump_per]
    have hg_cont : Continuous g := (periodicBump_continuous (by norm_num)).comp (continuous_id.sub continuous_const)
    refine ⟨K, c, rfl, ?_, ?_, ?_⟩
    · simp only [c, Int.cast_zero, abs_zero, zero_div, sub_zero, Complex.ofReal_one, one_mul,
        fcoeff, neg_zero, eChar_zero, mul_one]
      rw [intervalIntegral.integral_ofReal]
      have hper_pb : Function.Periodic (periodicBump (1 / 10)) 1 := periodicBump_per _
      have hshift : ∫ x in (0 : ℝ)..1, g x = ∫ x in (0 : ℝ)..1, periodicBump (1 / 10) x := by
        have := intervalIntegral.integral_comp_sub_right (periodicBump (1 / 10)) (13 / 20 : ℝ) (a := (0 : ℝ)) (b := 1)
        rw [this, show (0 : ℝ) - 13 / 20 = (-13 / 20 : ℝ) by norm_num,
          show (1 : ℝ) - 13 / 20 = (-13 / 20 : ℝ) + 1 by norm_num]
        have hp := hper_pb.intervalIntegral_add_eq (-13 / 20) 0
        simp only [zero_add] at hp; exact hp
      rw [hshift, periodicBump_integral (by norm_num) (by norm_num)]; norm_num
    · intro k hk
      simp only [c, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hk_le : |(k : ℝ)| ≤ K := by
        simp only [Finset.mem_Icc] at hk
        rw [abs_le]; exact ⟨by exact_mod_cast (by omega : -(K : ℤ) ≤ k), by exact_mod_cast (by omega : k ≤ (K : ℤ))⟩
      have h1 : |1 - |(k : ℝ)| / (K : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one (by exact_mod_cast hK1)).mpr hk_le))]
        linarith [div_nonneg (abs_nonneg (k : ℝ)) (Nat.cast_nonneg (α := ℝ) K)]
      have h2 : ‖fcoeff (fun u => (g u : ℂ)) k‖ ≤ 1 :=
        fcoeff_norm_le (fun u _ => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (periodicBump_bounds _ _).1]
          exact (periodicBump_bounds _ _).2) k
      exact mul_le_one₀ h1 (norm_nonneg _) h2
    · intro t
      rw [← fejer_conv_eq_trig_poly hK1 g hg_cont hg_per t]
      have hFK_c := fejerKernel_continuous K
      have hi : ∀ a b : ℝ, IntervalIntegrable (fun y => g (t - y) * fejerKernel K y) volume a b :=
        fun a b => ((hg_cont.comp (continuous_const.sub continuous_id)).mul hFK_c).intervalIntegrable a b
      by_cases ht : Int.fract t ∈ Icc (4 / 10 : ℝ) (9 / 10)
      · simp only [if_pos ht, sub_self]
        have hle : ∫ y in (0 : ℝ)..1, g (t - y) * fejerKernel K y ≤ 1 := by
          calc ∫ y in (0 : ℝ)..1, g (t - y) * fejerKernel K y
              ≤ ∫ y in (0 : ℝ)..1, fejerKernel K y :=
                intervalIntegral.integral_mono_on (by norm_num) (hi 0 1) (hFK_c.intervalIntegrable 0 1)
                  fun y _ => mul_le_of_le_one_left (fejerKernel_nonneg K y) (periodicBump_bounds _ _).2
            _ = 1 := fejerKernel_integral hK1
        linarith
      · simp only [if_neg ht, sub_zero]
        have hg_zero : ∀ y : ℝ, min (Int.fract y) (1 - Int.fract y) ≤ 1 / 20 → g (t - y) = 0 := by
          intro y hy
          obtain ⟨ny, hny⟩ := dist_int_of_le hy
          have hyn := abs_le.mp hny
          have hfr_t : Int.fract t < 4 / 10 ∨ 9 / 10 < Int.fract t := by
            simp only [Set.mem_Icc, not_and_or, not_le] at ht; exact ht
          apply periodicBump_eq_zero (by norm_num)
          set s := Int.fract t - (y - (ny : ℝ)) - 13 / 20
          have heq : Int.fract (t - y - 13 / 20) = Int.fract s := by
            rw [show t - y - 13 / 20 = s + ((⌊t⌋ - ny : ℤ) : ℝ) by
              push_cast; dsimp [s]; linarith [Int.fract_add_floor t], Int.fract_add_intCast]
          rw [heq]
          rcases hfr_t with hlo | hhi
          · have hfr_s : Int.fract s = 1 + s := by
              conv_lhs => rw [show s = (1 + s) + ((-1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast]
              rw [Int.fract_eq_self]
              exact ⟨by dsimp [s]; linarith [Int.fract_nonneg t, hyn.2], by dsimp [s]; linarith [hlo, hyn.1]⟩
            rw [hfr_s]; exact le_min (by dsimp [s]; linarith [Int.fract_nonneg t, hyn.2]) (by dsimp [s]; linarith [hlo, hyn.1])
          · have hfr_s : Int.fract s = s :=
              Int.fract_eq_self.mpr ⟨by dsimp [s]; linarith, by dsimp [s]; linarith [Int.fract_lt_one t]⟩
            rw [hfr_s]; exact le_min (by dsimp [s]; linarith) (by dsimp [s]; linarith [Int.fract_lt_one t])
        have hl : ∫ y in (0 : ℝ)..(1 / 20), g (t - y) * fejerKernel K y = 0 := by
          rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) (by
            filter_upwards with y hy; rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 20)] at hy
            rw [hg_zero y ((min_le_left _ _).trans (by
              rw [Int.fract_eq_self.mpr ⟨hy.1.le, by linarith [hy.2]⟩]; exact hy.2)), zero_mul])]; simp
        have hr : ∫ y in (19 / 20 : ℝ)..1, g (t - y) * fejerKernel K y = 0 := by
          rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) (by
            filter_upwards with y hy; rw [Set.uIoc_of_le (by norm_num : (19 / 20 : ℝ) ≤ 1)] at hy
            by_cases hy1 : y = 1
            · subst hy1; rw [hg_zero 1 (by norm_num), zero_mul]
            · rw [hg_zero y ((min_le_right _ _).trans (by
                rw [Int.fract_eq_self.mpr ⟨by linarith [hy.1], lt_of_le_of_ne hy.2 hy1⟩]; linarith [hy.1])), zero_mul])]; simp
        have hmid : ∫ y in (1 / 20 : ℝ)..(19 / 20), g (t - y) * fejerKernel K y ≤ 1 / 20 := by
          calc ∫ y in (1 / 20 : ℝ)..(19 / 20), g (t - y) * fejerKernel K y
              ≤ ∫ _y in (1 / 20 : ℝ)..(19 / 20), (1 / 20 : ℝ) :=
                intervalIntegral.integral_mono_on (by norm_num) (hi _ _) intervalIntegrable_const fun y hy => by
                  have hfk := fejerKernel_le_tail hK1 (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num)
                    (show y ∈ Icc (1 / 20 : ℝ) (1 - 1 / 20) by constructor <;> linarith [hy.1, hy.2])
                  have : 1 / (4 * (K : ℝ) * (1 / 20 : ℝ) ^ 2) = 1 / 20 := by norm_num [K]
                  exact (mul_le_of_le_one_left (fejerKernel_nonneg K y) (periodicBump_bounds _ _).2).trans (by linarith)
            _ = (9 / 10 : ℝ) * (1 / 20) := by simp; norm_num
            _ ≤ 1 / 20 := by norm_num
        have hsp1 := (intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 20)) (hi (1 / 20) (19 / 20))).symm
        have hsp2 := (intervalIntegral.integral_add_adjacent_intervals ((hi 0 (1 / 20)).trans (hi (1 / 20) (19 / 20))) (hi (19 / 20) 1)).symm
        linarith
  have fejer_approx_2d {K : ℕ} (hK : 1 ≤ K) {η B ε₀ : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2)
      (hB : 0 ≤ B) (hε₀ : 0 ≤ ε₀)
      (g : ℝ → ℝ → ℝ) (hg_meas : Measurable (Function.uncurry g))
      (hg_per1 : ∀ x y, g (x + 1) y = g x y) (hg_per2 : ∀ x y, g x (y + 1) = g x y)
      (hg_bd : ∀ x y, |g x y| ≤ B) :
      let S := Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ)
      let P : ℝ → ℝ → ℝ := fun x y =>
        ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g (x - u) (y - v) * fejerKernel K u * fejerKernel K v
      ∃ c : ℤ → ℤ → ℂ,
        c 0 0 = ((∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g u v : ℝ) : ℂ) ∧
        (∀ k₁ ∈ S, ∀ k₂ ∈ S, ‖c k₁ k₂‖ ≤ B) ∧
        (∀ x y : ℝ, P x y = (∑ k₁ ∈ S, ∑ k₂ ∈ S, c k₁ k₂ * eChar k₁ x * eChar k₂ y).re) ∧
        (∀ x y : ℝ, |P x y| ≤ B) ∧
        (∀ x y : ℝ,
          (∀ u v : ℝ, min (Int.fract u) (1 - Int.fract u) ≤ η →
            min (Int.fract v) (1 - Int.fract v) ≤ η → |g (x - u) (y - v) - g x y| ≤ ε₀) →
          |P x y - g x y| ≤ ε₀ + B / ((K : ℝ) * η ^ 2)) := by
    intro S P
    have hFK_c := fejerKernel_continuous K
    have hFK_bd : ∀ u, fejerKernel K u ≤ (K : ℝ) := fejerKernel_le_deg K hK
    have hFK_nn : ∀ u, 0 ≤ fejerKernel K u := fejerKernel_nonneg K
    have hFK_int : ∫ u in (0 : ℝ)..1, fejerKernel K u = 1 := fejerKernel_integral hK
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hprod_int : ∀ x y, Integrable (fun p : ℝ × ℝ =>
        g (x - p.1) (y - p.2) * fejerKernel K p.1 * fejerKernel K p.2)
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := fun x y =>
      Integrable.of_bound
        ((((hg_meas.comp ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))).mul
          (hFK_c.measurable.comp measurable_fst)).mul (hFK_c.measurable.comp measurable_snd))).aestronglyMeasurable
        (B * (K : ℝ) * (K : ℝ)) (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hFK_nn p.1), abs_of_nonneg (hFK_nn p.2)]
          exact mul_le_mul (mul_le_mul (hg_bd _ _) (hFK_bd _) (hFK_nn _) hB) (hFK_bd _) (hFK_nn _) (by positivity))
    have hslice_int : ∀ x y u, IntervalIntegrable (fun v => g (x - u) (y - v) * fejerKernel K v) volume 0 1 := fun x y u => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Integrable.of_bound
        ((hg_meas.comp (measurable_const.prodMk (measurable_const.sub measurable_id))).mul hFK_c.measurable).aestronglyMeasurable
        (B * (K : ℝ)) (Eventually.of_forall fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hFK_nn v)]
          exact mul_le_mul (hg_bd _ _) (hFK_bd _) (hFK_nn _) hB)
    let c : ℤ → ℤ → ℂ := fun k₁ k₂ =>
      (((1 - |(k₁ : ℝ)| / (K : ℝ) : ℝ) : ℂ) * ((1 - |(k₂ : ℝ)| / (K : ℝ) : ℝ) : ℂ)) *
        ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (g u v : ℂ) * eChar (-k₁) u * eChar (-k₂) v
    have hcoeff_bd : ∀ k₁ ∈ S, ∀ k₂ ∈ S, ‖c k₁ k₂‖ ≤ B := fun k₁ hk₁ k₂ hk₂ => by
      simp only [c, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hbd_k : ∀ k ∈ S, |1 - |(k : ℝ)| / (K : ℝ)| ≤ 1 := fun k hk => by
        simp only [S, Finset.mem_Icc] at hk
        have hkle : |(k : ℝ)| ≤ K := by
          rw [abs_le]; exact ⟨by exact_mod_cast (by omega : -(K : ℤ) ≤ k), by exact_mod_cast (by omega : k ≤ (K : ℤ))⟩
        rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hKpos).mpr hkle))]
        linarith [div_nonneg (abs_nonneg (k : ℝ)) (Nat.cast_nonneg (α := ℝ) K)]
      have hint_bd : ‖∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (g u v : ℂ) * eChar (-k₁) u * eChar (-k₂) v‖ ≤ B := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := B)
          (f := fun u => ∫ v in (0 : ℝ)..1, (g u v : ℂ) * eChar (-k₁) u * eChar (-k₂) v) fun u _ => by
            have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := B)
              (f := fun v => (g u v : ℂ) * eChar (-k₁) u * eChar (-k₂) v) fun v _ => by
                simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, eChar_norm, mul_one]; exact hg_bd u v
            simpa using h2
        simpa using h
      exact (mul_le_mul_of_nonneg_right (mul_le_one₀ (hbd_k k₁ hk₁) (abs_nonneg _) (hbd_k k₂ hk₂))
        (norm_nonneg _)).trans (by linarith)
    refine ⟨c, ?_, hcoeff_bd, ?_, ?_, ?_⟩
    · simp only [c, Int.cast_zero, abs_zero, zero_div, sub_zero, Complex.ofReal_one, one_mul,
        neg_zero, eChar_zero, mul_one]
      rw [← intervalIntegral.integral_ofReal]; congr 1; funext u; exact intervalIntegral.integral_ofReal
    · intro x y
      have hC : ((P x y : ℝ) : ℂ) = ∑ k₁ ∈ S, ∑ k₂ ∈ S, c k₁ k₂ * eChar k₁ x * eChar k₂ y := by
        dsimp only [P]; rw [← intervalIntegral.integral_ofReal]
        have hinner : ∀ u : ℝ,
            ((∫ v in (0 : ℝ)..1, g (x - u) (y - v) * fejerKernel K u * fejerKernel K v : ℝ) : ℂ) =
              ∑ k₂ ∈ S, (((1 - |(k₂ : ℝ)| / (K : ℝ) : ℝ) : ℂ) * eChar k₂ y) *
                ((∫ v in (0 : ℝ)..1, (g (x - u) v : ℂ) * eChar (-k₂) v) * ((fejerKernel K u : ℝ) : ℂ)) := fun u => by
          have h1 : (∫ v in (0 : ℝ)..1, g (x - u) (y - v) * fejerKernel K u * fejerKernel K v) =
              (∫ v in (0 : ℝ)..1, g (x - u) (y - v) * fejerKernel K v) * fejerKernel K u := by
            rw [← intervalIntegral.integral_mul_const]; exact intervalIntegral.integral_congr fun _ _ => by ring
          rw [h1, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
          rw [show (fun v : ℝ => ((g (x - u) (y - v) * fejerKernel K v : ℝ) : ℂ)) =
              fun v => (g (x - u) (y - v) : ℂ) * ((fejerKernel K v : ℝ) : ℂ) from funext fun _ => Complex.ofReal_mul _ _]
          rw [fejer_conv_eq_trig_poly_complex hK (fun v => (g (x - u) v : ℂ))
            (Complex.continuous_ofReal.measurable.comp (hg_meas.comp (measurable_const.prodMk measurable_id)))
            (fun v => by simp [hg_per2]) (fun v => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg_bd _ _) y,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by unfold fcoeff; ring
        simp_rw [hinner]
        have hF_m : ∀ k₂ : ℤ, Measurable (fun u : ℝ => ∫ v in (0 : ℝ)..1, (g u v : ℂ) * eChar (-k₂) v) := fun k₂ => by
          have : (fun u : ℝ => ∫ v in (0 : ℝ)..1, (g u v : ℂ) * eChar (-k₂) v) =
              fun u => ∫ v in Ioc (0 : ℝ) 1, (g u v : ℂ) * eChar (-k₂) v :=
            funext fun u => intervalIntegral.integral_of_le (by norm_num)
          rw [this]
          exact (StronglyMeasurable.integral_prod_right
            ((Complex.continuous_ofReal.measurable.comp hg_meas).mul
              ((eChar_continuous (-k₂)).measurable.comp measurable_snd)).stronglyMeasurable).measurable
        have hF_bd : ∀ k₂ u, ‖∫ v in (0 : ℝ)..1, (g u v : ℂ) * eChar (-k₂) v‖ ≤ B := fun k₂ u => by
          have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := B)
            (f := fun v => (g u v : ℂ) * eChar (-k₂) v) fun v _ => by
              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, eChar_norm, mul_one]; exact hg_bd _ _
          simpa using h
        rw [intervalIntegral.integral_finsetSum fun k₂ _ => by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          refine Integrable.of_bound
            (measurable_const.mul (((hF_m k₂).comp (measurable_const.sub measurable_id)).mul
              (Complex.continuous_ofReal.measurable.comp hFK_c.measurable))).aestronglyMeasurable
            (|1 - |(k₂ : ℝ)| / (K : ℝ)| * (B * (K : ℝ))) (Eventually.of_forall fun u => by
              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, eChar_norm, mul_one, abs_of_nonneg (hFK_nn u)]
              exact mul_le_mul_of_nonneg_left (mul_le_mul (hF_bd k₂ _) (hFK_bd u) (hFK_nn u) hB) (abs_nonneg _))]
        trans ∑ k₂ ∈ S, ∑ k₁ ∈ S, c k₁ k₂ * eChar k₁ x * eChar k₂ y
        · refine Finset.sum_congr rfl fun k₂ _ => ?_
          rw [intervalIntegral.integral_const_mul,
            fejer_conv_eq_trig_poly_complex hK (fun u => ∫ v in (0 : ℝ)..1, (g u v : ℂ) * eChar (-k₂) v)
              (hF_m k₂) (fun u => by congr 1; funext v; rw [hg_per1]) (hF_bd k₂) x,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          have hpull : fcoeff (fun u => ∫ v in (0 : ℝ)..1, (g u v : ℂ) * eChar (-k₂) v) k₁ =
              ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (g u v : ℂ) * eChar (-k₁) u * eChar (-k₂) v := by
            unfold fcoeff; refine intervalIntegral.integral_congr fun u _ => ?_
            rw [← intervalIntegral.integral_mul_const]
            exact intervalIntegral.integral_congr fun _ _ => by ring
          rw [hpull]; simp only [c]; ring
        · exact Finset.sum_comm
      exact congrArg Complex.re hC
    · intro x y
      have hinner : ∀ u : ℝ,
          |∫ v in (0 : ℝ)..1, g (x - u) (y - v) * fejerKernel K u * fejerKernel K v| ≤ B * fejerKernel K u := fun u => by
        have h1 : (∫ v in (0 : ℝ)..1, g (x - u) (y - v) * fejerKernel K u * fejerKernel K v) =
            (∫ v in (0 : ℝ)..1, g (x - u) (y - v) * fejerKernel K v) * fejerKernel K u := by
          rw [← intervalIntegral.integral_mul_const]; exact intervalIntegral.integral_congr fun _ _ => by ring
        rw [h1, abs_mul, abs_of_nonneg (hFK_nn u)]
        refine mul_le_mul_of_nonneg_right ?_ (hFK_nn u)
        calc |∫ v in (0 : ℝ)..1, g (x - u) (y - v) * fejerKernel K v|
            ≤ ∫ v in (0 : ℝ)..1, |g (x - u) (y - v) * fejerKernel K v| :=
              intervalIntegral.abs_integral_le_integral_abs (by norm_num)
          _ ≤ ∫ v in (0 : ℝ)..1, B * fejerKernel K v :=
              intervalIntegral.integral_mono_on (by norm_num) (hslice_int x y u).abs
                (hFK_c.intervalIntegrable 0 1 |>.const_mul B) fun v _ => by
                  rw [abs_mul, abs_of_nonneg (hFK_nn v)]
                  exact mul_le_mul_of_nonneg_right (hg_bd _ _) (hFK_nn v)
          _ = B := by rw [intervalIntegral.integral_const_mul, hFK_int, mul_one]
      have hP_int : IntervalIntegrable (fun u =>
          ∫ v in (0 : ℝ)..1, g (x - u) (y - v) * fejerKernel K u * fejerKernel K v) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        have hpl := (hprod_int x y).integral_prod_left
        exact hpl.congr (Eventually.of_forall fun u => (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm)
      calc |P x y| ≤ ∫ u in (0 : ℝ)..1, |∫ v in (0 : ℝ)..1, g (x - u) (y - v) * fejerKernel K u * fejerKernel K v| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ u in (0 : ℝ)..1, B * fejerKernel K u :=
            intervalIntegral.integral_mono_on (by norm_num) hP_int.abs (hFK_c.intervalIntegrable 0 1 |>.const_mul B) fun u _ => hinner u
        _ = B := by rw [intervalIntegral.integral_const_mul, hFK_int, mul_one]
    · intro x y hloc
      let ind : ℝ → ℝ := fun t => if t ∈ Icc η (1 - η) then 1 else 0
      have hind_int : IntervalIntegrable (fun t => ind t * fejerKernel K t) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        refine Integrable.of_bound
          ((Measurable.ite measurableSet_Icc measurable_const measurable_const).mul
            hFK_c.measurable).aestronglyMeasurable (K : ℝ) (Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hFK_nn t)]
            have h1 : |ind t| ≤ 1 := by dsimp [ind]; split_ifs <;> norm_num
            exact (mul_le_mul h1 (hFK_bd t) (hFK_nn t) zero_le_one).trans_eq (one_mul _))
      have hind_le : ∫ t in (0 : ℝ)..1, ind t * fejerKernel K t ≤ 1 / (4 * (K : ℝ) * η ^ 2) := by
        have hi1 : IntervalIntegrable (fun t => ind t * fejerKernel K t) volume 0 η :=
          hind_int.mono_set (by rw [Set.uIcc_of_le hη.le, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact fun z hz => ⟨hz.1, by linarith [hz.2]⟩)
        have hi2 : IntervalIntegrable (fun t => ind t * fejerKernel K t) volume η (1 - η) :=
          hind_int.mono_set (by rw [Set.uIcc_of_le (by linarith : η ≤ 1 - η), Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
        have hi3 : IntervalIntegrable (fun t => ind t * fejerKernel K t) volume (1 - η) 1 :=
          hind_int.mono_set (by rw [Set.uIcc_of_le (by linarith : 1 - η ≤ 1), Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact fun z hz => ⟨by linarith [hz.1], hz.2⟩)
        have hsp1 := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
        have hsp2 := (intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3).symm
        have hl0 : ∫ t in (0 : ℝ)..η, ind t * fejerKernel K t = 0 := by
          rw [intervalIntegral.integral_congr_ae (g := fun _ => 0) (by
            filter_upwards [show ∀ᵐ t : ℝ, t ≠ η by rw [ae_iff]; simp] with t hne ht
            rw [Set.uIoc_of_le hη.le] at ht
            simp [ind, show ¬ η ≤ t by linarith [lt_of_le_of_ne ht.2 hne]])]; simp
        have hr0 : ∫ t in (1 - η)..1, ind t * fejerKernel K t = 0 := by
          rw [intervalIntegral.integral_congr_ae (g := fun _ => 0) (by
            filter_upwards with t ht; rw [Set.uIoc_of_le (by linarith : 1 - η ≤ 1)] at ht
            simp [ind, show ¬ t ≤ 1 - η by linarith [ht.1]])]; simp
        have hmid : ∫ t in η..(1 - η), ind t * fejerKernel K t ≤ 1 / (4 * (K : ℝ) * η ^ 2) := by
          calc ∫ t in η..(1 - η), ind t * fejerKernel K t
              ≤ ∫ _t in η..(1 - η), (1 / (4 * (K : ℝ) * η ^ 2)) :=
                intervalIntegral.integral_mono_on (by linarith) hi2 intervalIntegrable_const
                  fun t ht => by simp only [ind, if_pos ht, one_mul]; exact fejerKernel_le_tail hK hη hη2 ht
            _ = (1 - 2 * η) * (1 / (4 * (K : ℝ) * η ^ 2)) := by simp; ring
            _ ≤ 1 / (4 * (K : ℝ) * η ^ 2) := mul_le_of_le_one_left (by positivity) (by linarith)
        linarith
      have hbad_ind : ∀ u v : ℝ, u ∈ Ioc (0 : ℝ) 1 → v ∈ Ioc (0 : ℝ) 1 →
          |g (x - u) (y - v) - g x y| ≤ ε₀ + 2 * B * (ind u + ind v) := fun u v hu hv => by
        by_cases hu_m : u ∈ Icc η (1 - η)
        · simp only [ind, if_pos hu_m]
          have : 0 ≤ (if v ∈ Icc η (1 - η) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          nlinarith [abs_sub (g (x - u) (y - v)) (g x y), hg_bd (x - u) (y - v), hg_bd x y]
        · by_cases hv_m : v ∈ Icc η (1 - η)
          · simp only [ind, if_neg hu_m, if_pos hv_m, zero_add, mul_one]
            linarith [abs_sub (g (x - u) (y - v)) (g x y), hg_bd (x - u) (y - v), hg_bd x y]
          · simp only [ind, if_neg hu_m, if_neg hv_m, add_zero, mul_zero]
            have hd_of : ∀ z ∈ Ioc (0 : ℝ) 1, z ∉ Icc η (1 - η) → min (Int.fract z) (1 - Int.fract z) ≤ η :=
              fun z hz hzm => by
                by_cases hz1 : z = 1
                · subst hz1; simp [hη.le]
                · rw [Int.fract_eq_self.mpr ⟨hz.1.le, lt_of_le_of_ne hz.2 hz1⟩]
                  simp only [Set.mem_Icc, not_and_or, not_le] at hzm
                  rcases hzm with h | h
                  · exact (min_le_left _ _).trans h.le
                  · exact (min_le_right _ _).trans (by linarith)
            exact hloc u v (hd_of u hu hu_m) (hd_of v hv hv_m)
      have hsub_eq : P x y - g x y =
          ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (g (x - u) (y - v) - g x y) * fejerKernel K u * fejerKernel K v := by
        have hgu_eq : ∀ u : ℝ, ∫ v in (0 : ℝ)..1, g x y * fejerKernel K u * fejerKernel K v = g x y * fejerKernel K u :=
          fun u => by rw [intervalIntegral.integral_const_mul, hFK_int, mul_one]
        have hg_eq : g x y = ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g x y * fejerKernel K u * fejerKernel K v := by
          simp_rw [hgu_eq, intervalIntegral.integral_const_mul, hFK_int, mul_one]
        conv_lhs => rw [hg_eq]
        rw [← intervalIntegral.integral_sub
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
            ((hprod_int x y).integral_prod_left.congr (Eventually.of_forall fun u =>
              (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm)))
          (by simp_rw [hgu_eq]; exact (hFK_c.intervalIntegrable 0 1).const_mul _)]
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [← intervalIntegral.integral_sub
          (((hslice_int x y u).const_mul (fejerKernel K u)).congr fun _ _ => by ring)
          ((hFK_c.intervalIntegrable 0 1).const_mul _)]
        exact intervalIntegral.integral_congr fun _ _ => by ring
      rw [hsub_eq]
      have hinner_bd : ∀ u ∈ Ioc (0 : ℝ) 1,
          |∫ v in (0 : ℝ)..1, (g (x - u) (y - v) - g x y) * fejerKernel K u * fejerKernel K v| ≤
            (ε₀ + 2 * B * ind u) * fejerKernel K u + (2 * B * ∫ v in (0 : ℝ)..1, ind v * fejerKernel K v) * fejerKernel K u := fun u hu => by
        calc _ ≤ ∫ v in (0 : ℝ)..1, |(g (x - u) (y - v) - g x y) * fejerKernel K u * fejerKernel K v| :=
              intervalIntegral.abs_integral_le_integral_abs (by norm_num)
          _ ≤ ∫ v in (0 : ℝ)..1, ((ε₀ + 2 * B * ind u) * fejerKernel K u * fejerKernel K v +
                (2 * B * fejerKernel K u) * (ind v * fejerKernel K v)) := by
              have hli : IntervalIntegrable (fun v => (g (x - u) (y - v) - g x y) * fejerKernel K u * fejerKernel K v) volume 0 1 := by
                have h1 := ((hslice_int x y u).sub ((hFK_c.intervalIntegrable 0 1).const_mul (g x y))).const_mul (fejerKernel K u)
                exact h1.congr fun v _ => by ring
              refine intervalIntegral.integral_mono_on (by norm_num) hli.abs
                (((hFK_c.intervalIntegrable 0 1).const_mul _).add (hind_int.const_mul _)) ?_
              intro v hv
              by_cases hv0 : v = 0
              · subst hv0; simp only [abs_mul, abs_of_nonneg (hFK_nn u), abs_of_nonneg (hFK_nn 0)]
                linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (show |g (x - u) (y - 0) - g x y| ≤ ε₀ + 2 * B * (ind u + ind 0) by
                    by_cases hu_m : u ∈ Icc η (1 - η)
                    · simp only [ind, if_pos hu_m]; have : 0 ≤ (if (0 : ℝ) ∈ Icc η (1 - η) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
                      nlinarith [abs_sub (g (x - u) (y - 0)) (g x y), hg_bd (x - u) (y - 0), hg_bd x y]
                    · simp only [ind, if_neg hu_m, zero_add]
                      have hdu : min (Int.fract u) (1 - Int.fract u) ≤ η := by
                        by_cases hu1 : u = 1
                        · subst hu1; simp [hη.le]
                        · rw [Int.fract_eq_self.mpr ⟨hu.1.le, lt_of_le_of_ne hu.2 hu1⟩]
                          simp only [Set.mem_Icc, not_and_or, not_le] at hu_m
                          rcases hu_m with h | h; exact (min_le_left _ _).trans h.le; exact (min_le_right _ _).trans (by linarith)
                      have : (0 : ℝ) ∉ Icc η (1 - η) := fun hm => by linarith [hm.1]
                      simp only [this, ↓reduceIte, mul_zero, add_zero]
                      exact hloc u 0 hdu (by simp [hη.le])) (hFK_nn u)) (hFK_nn 0)]
              · rw [abs_mul, abs_mul, abs_of_nonneg (hFK_nn u), abs_of_nonneg (hFK_nn v)]
                linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbad_ind u v hu ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0), hv.2⟩) (hFK_nn u)) (hFK_nn v)]
          _ = _ := by
              rw [intervalIntegral.integral_add ((hFK_c.intervalIntegrable 0 1).const_mul _) (hind_int.const_mul _),
                intervalIntegral.integral_const_mul, hFK_int, mul_one, intervalIntegral.integral_const_mul]; ring
      have hconst_prod_int : Integrable (fun p : ℝ × ℝ => g x y * fejerKernel K p.1 * fejerKernel K p.2)
          ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
        Integrable.of_bound ((measurable_const.mul (hFK_c.measurable.comp measurable_fst)).mul (hFK_c.measurable.comp measurable_snd)).aestronglyMeasurable
          (B * (K : ℝ) * (K : ℝ)) (Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hFK_nn p.1), abs_of_nonneg (hFK_nn p.2)]
            exact mul_le_mul (mul_le_mul (hg_bd _ _) (hFK_bd _) (hFK_nn _) hB) (hFK_bd _) (hFK_nn _) (by positivity))
      have hsub_int : IntervalIntegrable (fun u =>
          ∫ v in (0 : ℝ)..1, (g (x - u) (y - v) - g x y) * fejerKernel K u * fejerKernel K v) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        have hd := (hprod_int x y).sub hconst_prod_int
        exact hd.integral_prod_left.congr (Eventually.of_forall fun u => by
          dsimp only
          rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          exact congrArg (fun fn : ℝ → ℝ => ∫ v in Ioc (0 : ℝ) 1, fn v)
            (funext fun v => by
              show g (x - u) (y - v) * fejerKernel K u * fejerKernel K v -
                g x y * fejerKernel K u * fejerKernel K v =
                (g (x - u) (y - v) - g x y) * fejerKernel K u * fejerKernel K v
              ring))
      calc _ ≤ ∫ u in (0 : ℝ)..1, |∫ v in (0 : ℝ)..1, (g (x - u) (y - v) - g x y) * fejerKernel K u * fejerKernel K v| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ u in (0 : ℝ)..1, ((ε₀ + 2 * B * ∫ v in (0 : ℝ)..1, ind v * fejerKernel K v) * fejerKernel K u +
              (2 * B) * (ind u * fejerKernel K u)) := by
            rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
              intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
            refine integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hsub_int.abs)
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
                (((hFK_c.intervalIntegrable 0 1).const_mul _).add (hind_int.const_mul _))) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            linarith [hinner_bd u hu]
        _ = ε₀ + 4 * B * ∫ t in (0 : ℝ)..1, ind t * fejerKernel K t := by
            rw [intervalIntegral.integral_add ((hFK_c.intervalIntegrable 0 1).const_mul _) (hind_int.const_mul _),
              intervalIntegral.integral_const_mul, hFK_int, mul_one, intervalIntegral.integral_const_mul]; ring
        _ ≤ ε₀ + 4 * B * (1 / (4 * (K : ℝ) * η ^ 2)) := by nlinarith
        _ = ε₀ + B / ((K : ℝ) * η ^ 2) := by field_simp [hKpos.ne', hη.ne']
  have toralShear_measurePreserving (a : ℤ) :
      MeasurePreserving (fun p : ℝ × ℝ => (Int.fract ((a : ℝ) * p.1 + p.2), p.1))
        ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1)))
        ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))) := by
    set μ := volume.restrict (Set.Ico (0 : ℝ) 1)
    have hm_rot : ∀ c : ℝ, MeasurePreserving (fun y : ℝ => Int.fract (c + y)) μ μ := fun c => by
      have hmf : Measurable (fun y : ℝ => Int.fract (c + y)) :=
        measurable_fract.comp (measurable_const.add measurable_id)
      refine ⟨hmf, Measure.ext fun s hs => ?_⟩
      rw [Measure.map_apply hmf hs]
      set c' := Int.fract c
      have hc'0 : 0 ≤ c' := Int.fract_nonneg c
      have hc'1 : c' < 1 := Int.fract_lt_one c
      have hrew : (fun y : ℝ => Int.fract (c + y)) = fun y => Int.fract (c' + y) := funext fun y => by
        rw [show c + y = c' + y + (⌊c⌋ : ℝ) by linarith [Int.fract_add_floor c], Int.fract_add_intCast]
      have hmf' : Measurable (fun y : ℝ => Int.fract (c' + y)) :=
        measurable_fract.comp (measurable_const.add measurable_id)
      rw [hrew, Measure.restrict_apply (hmf' hs)]
      have hpart : Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) (1 - c') ∪ Set.Ico (1 - c') 1 :=
        (Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
      have hdisj : Disjoint ((fun y => Int.fract (c' + y)) ⁻¹' s ∩ Set.Ico (0 : ℝ) (1 - c'))
          ((fun y => Int.fract (c' + y)) ⁻¹' s ∩ Set.Ico (1 - c') 1) :=
        Disjoint.mono Set.inter_subset_right Set.inter_subset_right Set.Ico_disjoint_Ico_same
      rw [hpart, Set.inter_union_distrib_left, measure_union hdisj ((hmf' hs).inter measurableSet_Ico)]
      have ht1 : volume ((fun y => Int.fract (c' + y)) ⁻¹' s ∩ Set.Ico (0 : ℝ) (1 - c')) = volume (s ∩ Set.Ico c' 1) := by
        rw [← measure_preimage_add_right volume c' (s ∩ Set.Ico c' 1)]
        congr 1; ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
        constructor
        · rintro ⟨hy, h0, h1⟩
          rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, add_comm] at hy
          exact ⟨hy, by linarith, by linarith⟩
        · rintro ⟨hy, h0, h1⟩
          exact ⟨by rwa [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, add_comm], by linarith, by linarith⟩
      have ht2 : volume ((fun y => Int.fract (c' + y)) ⁻¹' s ∩ Set.Ico (1 - c') 1) = volume (s ∩ Set.Ico 0 c') := by
        rw [← measure_preimage_add_right volume (c' - 1) (s ∩ Set.Ico 0 c')]
        congr 1; ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
        have hfeq : ∀ z : ℝ, 1 - c' ≤ z → z < 1 → Int.fract (c' + z) = z + (c' - 1) := fun z h0 h1 => by
          rw [show c' + z = (z + (c' - 1)) + (1 : ℤ) by push_cast; ring,
            Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        constructor
        · rintro ⟨hy, h0, h1⟩; rw [hfeq y h0 h1] at hy; exact ⟨hy, by linarith, by linarith⟩
        · rintro ⟨hy, h0, h1⟩; exact ⟨by rwa [hfeq y (by linarith) (by linarith)], by linarith, by linarith⟩
      rw [ht1, ht2, add_comm, ← measure_union (Disjoint.mono Set.inter_subset_right Set.inter_subset_right Set.Ico_disjoint_Ico_same)
        (hs.inter measurableSet_Ico), ← Set.inter_union_distrib_left,
        Set.Ico_union_Ico_eq_Ico hc'0 hc'1.le, Measure.restrict_apply hs]
    have hm : Measurable (fun p : ℝ × ℝ => (Int.fract ((a : ℝ) * p.1 + p.2), p.1)) :=
      (measurable_fract.comp ((measurable_const.mul measurable_fst).add measurable_snd)).prodMk measurable_fst
    refine ⟨hm, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.prod_apply_symm hs]
    refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
    have hmp := (hm_rot ((a : ℝ) * x)).map_eq
    have hsec : MeasurableSet {u : ℝ | (u, x) ∈ s} := (measurable_id.prodMk measurable_const) hs
    have h := congrArg (fun m : Measure ℝ => m {u : ℝ | (u, x) ∈ s}) hmp
    have hmf_x : Measurable (fun y : ℝ => Int.fract ((a : ℝ) * x + y)) :=
      measurable_fract.comp (measurable_const.add measurable_id)
    rw [Measure.map_apply hmf_x hsec] at h
    exact h
  refine ⟨eChar_norm, eChar_add, eChar_add_int, eChar_zero, eChar_continuous, fejerKernel_nonneg, fejerKernel_continuous, fejerKernel_integral, fejerKernel_le_tail, fejerKernel_le_deg, fejer_conv_eq_trig_poly_complex, saw_cos_approx, bump_trig_upper, reset_trig_lower, fejer_approx_2d⟩

set_option maxHeartbeats 2000000 in
lemma tail_helpers_bundle :
  let cfAlpha : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x))
  let cfDigit : ℝ → ℕ → ℕ := fun α j => ⌊1 / cfAlpha α j⌋₊
  let convPair2 : ℝ → ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun α =>
    Nat.rec ((0, 1), (1, cfDigit α 0)) (fun j st =>
      (st.2, (cfDigit α (j + 1) * st.2.1 + st.1.1, cfDigit α (j + 1) * st.2.2 + st.1.2)))
  let convPair : ℝ → ℕ → ℕ × ℕ := fun α j => (convPair2 α j).1
  let convP : ℝ → ℕ → ℕ := fun α j => (convPair α j).1
  let convQ : ℝ → ℕ → ℕ := fun α j => (convPair α j).2
  let convQPrev : ℝ → ℕ → ℕ := fun α => Nat.rec 0 (fun j _ => convQ α j)
  let convTheta : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun j th => cfAlpha α (j + 1) * th)
  let convThetaPrev : ℝ → ℕ → ℝ := fun α => Nat.rec 1 (fun j _ => convTheta α j)
  let sawSum : ℝ → ℕ → ℝ := fun α n => ∑ k ∈ Icc 1 n, ((1 : ℝ) / 2 - Int.fract (α * k))
  let recN : ℝ → ℕ → ℕ → ℕ := fun α n => Nat.rec n (fun j k => ⌊(k : ℝ) * cfAlpha α j⌋₊)
  let recU : ℝ → ℕ → ℕ → ℝ := fun α n j => Int.fract (Nat.cast (recN α n j) * cfAlpha α j)
  let recErr : ℝ → ℕ → ℕ → ℝ := fun α n j => (n : ℝ) * convThetaPrev α j - Nat.cast (recN α n j)
  let recTerm : ℝ → ℕ → ℕ → ℝ := fun α n j => (1 / 2 : ℝ) * (recU α n j / cfAlpha α j) * (1 - recU α n j) - recU α n j / 2
  let gaussMap : ℝ → ℝ := fun x => Int.fract (1 / x)
  let gaussDensity : ℝ → ℝ := fun x => (Real.log 2)⁻¹ * (1 + x)⁻¹
  let gaussMeasure : Measure ℝ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (gaussDensity x))
  let cylTuple : List ℕ → ℕ × ℕ × ℕ × ℕ := List.rec (0, 1, 1, 0) (fun d _ st =>
    let (p, q, p', q') := st; (q, d * q + p, q', d * q' + p'))
  let cylMap : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; ((p : ℝ) + (p' : ℝ) * y) / ((q : ℝ) + (q' : ℝ) * y)
  let cylWeight : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; (1 + y) / (((q + p : ℝ) + (q' + p' : ℝ) * y) * ((q : ℝ) + (q' : ℝ) * y))
  let transferOp : (ℝ → ℝ) → ℝ → ℝ := fun g x => ∑' d : ℕ, cylWeight [d + 1] x * g (cylMap [d + 1] x)
  let gaussDelta : ℝ := (1 / 4 : ℝ) * Real.exp (-3 / 2)
  let renormP2 : (ℝ → ℝ) → ℝ → ℝ := fun g x => (transferOp (transferOp g) x - gaussDelta) / (1 - gaussDelta)
  let gaussMixRho : ℝ := Real.sqrt (1 - gaussDelta)
  let gaussMixC : ℝ := (Real.exp 2 - 1) / gaussMixRho
  let InCone2 : (ℝ → ℝ) → Prop := fun g => (∀ x ∈ Icc (0 : ℝ) 1, 0 < g x) ∧ Measurable g ∧ (∫ x, g x ∂gaussMeasure = 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, g x ≤ Real.exp (2 * |x - y|) * g y
  let gaussInvDensity : ℝ → ℝ := fun x => Real.log 2 * (1 + x)
  let cylSet : List ℕ → Set ℝ := fun w => cylMap w '' Ioo (0 : ℝ) 1
  let truncNegLog : ℝ → ℝ → ℝ := fun L x => 1 + min (-Real.log x) L
  let eChar : ℤ → ℝ → ℂ := fun k u => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))
  let fcoeff : (ℝ → ℂ) → ℤ → ℂ := fun g k => ∫ u in (0 : ℝ)..1, g u * eChar (-k) u
  let fejerKernel : ℕ → ℝ → ℝ := fun K x => (1 / (K : ℝ)) * ‖∑ j ∈ Finset.range K, eChar (j : ℤ) x‖ ^ 2
  let periodicBump : ℝ → ℝ → ℝ := fun δ t => max 0 (min 1 ((2 * δ - min (Int.fract t) (1 - Int.fract t)) / δ))
  (∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)), Irrational α) ∧
  (∀ (x y : ℝ), ‖eChar 1 x - eChar 1 y‖ ≤ 2 * Real.pi * |x - y|) ∧
  (∀ (j : ℕ), Measurable (fun α : ℝ => cfDigit α j)) ∧
  (∀ (k : ℕ), Measurable (fun α : ℝ => convQ α k)) ∧
  (∀ k : ℕ, Measurable (fun α : ℝ => convTheta α k)) ∧
  (∀ (n : ℕ), ∀ j : ℕ, Measurable (fun α : ℝ => recN α n j)) ∧
  (∀ (n j : ℕ), Measurable (fun α : ℝ => recTerm α n j)) ∧
  (∀ (n : ℕ), Measurable (fun α : ℝ => sawSum α n)) := by
  intro cfAlpha cfDigit convPair2 convPair convP convQ convQPrev convTheta convThetaPrev sawSum recN recU recErr recTerm gaussMap gaussDensity gaussMeasure cylTuple cylMap cylWeight transferOp gaussDelta renormP2 gaussMixRho gaussMixC InCone2 gaussInvDensity cylSet truncNegLog eChar fcoeff fejerKernel periodicBump
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := ostrowski_bundle
  obtain ⟨_, _, _, _, _, _⟩ := reciprocity_bundle
  obtain ⟨_t_gauss_map_bundle_0, _, _t_gauss_map_bundle_2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _t_gauss_map_bundle_26, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := gauss_map_bundle
  have isProb_gaussMeasure : IsProbabilityMeasure gaussMeasure := _t_gauss_map_bundle_0
  have gaussMap_iter_eq_cfAlpha : ∀ (α : ℝ), ∀ k : ℕ, gaussMap^[k] α = cfAlpha α k := _t_gauss_map_bundle_2
  have measurable_gaussMap : Measurable gaussMap := _t_gauss_map_bundle_26
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := gauss_mixing_bundle
  obtain ⟨_t_fourier_tools_bundle_0, _t_fourier_tools_bundle_1, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := fourier_tools_bundle
  have eChar_norm : ∀ (k : ℤ) (u : ℝ), ‖eChar k u‖ = 1 := _t_fourier_tools_bundle_0
  have eChar_add : ∀ (k : ℤ) (u v : ℝ), eChar k (u + v) = eChar k u * eChar k v := _t_fourier_tools_bundle_1
  haveI : IsProbabilityMeasure gaussMeasure := isProb_gaussMeasure
  have ae_irrational_Ioo : ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)), Irrational α := by
    rw [ae_iff]
    have hq : {x : ℝ | ¬Irrational x} = Set.range ((↑) : ℚ → ℝ) := by ext x; simp [Irrational]
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq
      (by rw [hq]; exact (Set.countable_range _).measure_zero volume))
  have measurable_cfDigit (j : ℕ) : Measurable (fun α : ℝ => cfDigit α j) := by
    have heq : (fun α : ℝ => cfAlpha α j) = gaussMap^[j] :=
      funext fun α => (gaussMap_iter_eq_cfAlpha α j).symm
    exact Nat.measurable_floor.comp (measurable_const.div (by rw [heq]; exact measurable_gaussMap.iterate j))
  have measurable_convPair (k : ℕ) :
      Measurable (fun α : ℝ => (convPair α k).1) ∧ Measurable (fun α : ℝ => (convPair α k).2) := by
    induction k using Nat.strongRecOn with
    | ind k ih => cases k with
      | zero => exact ⟨measurable_const, measurable_const⟩
      | succ k => cases k with
        | zero => exact ⟨measurable_const, measurable_cfDigit 0⟩
        | succ j =>
            exact ⟨((measurable_cfDigit (j + 1)).mul (ih (j + 1) (by omega)).1).add (ih j (by omega)).1,
              ((measurable_cfDigit (j + 1)).mul (ih (j + 1) (by omega)).2).add (ih j (by omega)).2⟩
  have measurable_convQ (k : ℕ) : Measurable (fun α : ℝ => convQ α k) := (measurable_convPair k).2
  let rec measurable_convTheta : ∀ k : ℕ, Measurable (fun α : ℝ => convTheta α k)
    | 0 => measurable_id
    | j + 1 =>
        have heq : (fun α : ℝ => cfAlpha α (j + 1)) = gaussMap^[j + 1] :=
          funext fun α => (gaussMap_iter_eq_cfAlpha α (j + 1)).symm
        (by rw [heq]; exact measurable_gaussMap.iterate (j + 1) : Measurable (fun α => cfAlpha α (j + 1))).mul
          (measurable_convTheta j)
  let rec measurable_recN (n : ℕ) : ∀ j : ℕ, Measurable (fun α : ℝ => recN α n j)
    | 0 => measurable_const
    | j + 1 =>
        have heq : (fun α : ℝ => cfAlpha α j) = gaussMap^[j] :=
          funext fun α => (gaussMap_iter_eq_cfAlpha α j).symm
        Nat.measurable_floor.comp (((measurable_of_countable (fun m : ℕ => (m : ℝ))).comp
          (measurable_recN n j)).mul (by rw [heq]; exact measurable_gaussMap.iterate j))
  have measurable_recU (n j : ℕ) : Measurable (fun α : ℝ => recU α n j) := by
    have heq : (fun α : ℝ => cfAlpha α j) = gaussMap^[j] :=
      funext fun α => (gaussMap_iter_eq_cfAlpha α j).symm
    exact measurable_fract.comp (((measurable_of_countable (fun m : ℕ => (m : ℝ))).comp
      (measurable_recN n j)).mul (by rw [heq]; exact measurable_gaussMap.iterate j))
  have measurable_recTerm (n j : ℕ) : Measurable (fun α : ℝ => recTerm α n j) := by
    have heq : (fun α : ℝ => cfAlpha α j) = gaussMap^[j] :=
      funext fun α => (gaussMap_iter_eq_cfAlpha α j).symm
    unfold recTerm
    exact ((measurable_const.mul ((measurable_recU n j).div
      (by rw [heq]; exact measurable_gaussMap.iterate j))).mul
      (measurable_const.sub (measurable_recU n j))).sub ((measurable_recU n j).div_const 2)
  have measurable_sawSum (n : ℕ) : Measurable (fun α : ℝ => sawSum α n) :=
    Finset.measurable_sum _ fun _ _ => measurable_const.sub (measurable_fract.comp (measurable_id.mul_const _))
  have eChar_sub_norm_le (x y : ℝ) : ‖eChar 1 x - eChar 1 y‖ ≤ 2 * Real.pi * |x - y| := by
    have heq : eChar 1 x - eChar 1 y = eChar 1 y * (eChar 1 (x - y) - 1) := by
      rw [mul_sub, mul_one, ← eChar_add]; congr 2; ring
    rw [heq, norm_mul, eChar_norm, one_mul]
    have h1 : ‖Complex.exp (Complex.I * (2 * Real.pi * (x - y))) - 1‖ ≤ |2 * Real.pi * (x - y)| := by
      have hnorm : ‖Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) - 1‖ ≤ ‖2 * Real.pi * (x - y)‖ :=
        Real.norm_exp_I_mul_ofReal_sub_one_le
      simpa [Real.norm_eq_abs] using hnorm
    have h2 : eChar 1 (x - y) = Complex.exp (Complex.I * (2 * Real.pi * (x - y))) := by
      simp [eChar]; ring_nf
    rw [h2]
    exact h1.trans_eq (by rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)])
  refine ⟨ae_irrational_Ioo, eChar_sub_norm_le, measurable_cfDigit, measurable_convQ, measurable_convTheta, measurable_recN, measurable_recTerm, measurable_sawSum⟩

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1002_erdos_1002_R1.H1 := by
  intro h1 h2 h3 h4
  let cfAlpha : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x))
  let cfDigit : ℝ → ℕ → ℕ := fun α j => ⌊1 / cfAlpha α j⌋₊
  let convPair2 : ℝ → ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun α =>
    Nat.rec ((0, 1), (1, cfDigit α 0)) (fun j st =>
      (st.2, (cfDigit α (j + 1) * st.2.1 + st.1.1, cfDigit α (j + 1) * st.2.2 + st.1.2)))
  let convPair : ℝ → ℕ → ℕ × ℕ := fun α j => (convPair2 α j).1
  let convP : ℝ → ℕ → ℕ := fun α j => (convPair α j).1
  let convQ : ℝ → ℕ → ℕ := fun α j => (convPair α j).2
  let convQPrev : ℝ → ℕ → ℕ := fun α => Nat.rec 0 (fun j _ => convQ α j)
  let convTheta : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun j th => cfAlpha α (j + 1) * th)
  let convThetaPrev : ℝ → ℕ → ℝ := fun α => Nat.rec 1 (fun j _ => convTheta α j)
  let sawSum : ℝ → ℕ → ℝ := fun α n => ∑ k ∈ Icc 1 n, ((1 : ℝ) / 2 - Int.fract (α * k))
  let recN : ℝ → ℕ → ℕ → ℕ := fun α n => Nat.rec n (fun j k => ⌊(k : ℝ) * cfAlpha α j⌋₊)
  let recU : ℝ → ℕ → ℕ → ℝ := fun α n j => Int.fract (Nat.cast (recN α n j) * cfAlpha α j)
  let recErr : ℝ → ℕ → ℕ → ℝ := fun α n j => (n : ℝ) * convThetaPrev α j - Nat.cast (recN α n j)
  let recTerm : ℝ → ℕ → ℕ → ℝ := fun α n j => (1 / 2 : ℝ) * (recU α n j / cfAlpha α j) * (1 - recU α n j) - recU α n j / 2
  let gaussMap : ℝ → ℝ := fun x => Int.fract (1 / x)
  let gaussDensity : ℝ → ℝ := fun x => (Real.log 2)⁻¹ * (1 + x)⁻¹
  let gaussMeasure : Measure ℝ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (gaussDensity x))
  let cylTuple : List ℕ → ℕ × ℕ × ℕ × ℕ := List.rec (0, 1, 1, 0) (fun d _ st =>
    let (p, q, p', q') := st; (q, d * q + p, q', d * q' + p'))
  let cylMap : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; ((p : ℝ) + (p' : ℝ) * y) / ((q : ℝ) + (q' : ℝ) * y)
  let cylWeight : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; (1 + y) / (((q + p : ℝ) + (q' + p' : ℝ) * y) * ((q : ℝ) + (q' : ℝ) * y))
  let transferOp : (ℝ → ℝ) → ℝ → ℝ := fun g x => ∑' d : ℕ, cylWeight [d + 1] x * g (cylMap [d + 1] x)
  let gaussDelta : ℝ := (1 / 4 : ℝ) * Real.exp (-3 / 2)
  let renormP2 : (ℝ → ℝ) → ℝ → ℝ := fun g x => (transferOp (transferOp g) x - gaussDelta) / (1 - gaussDelta)
  let gaussMixRho : ℝ := Real.sqrt (1 - gaussDelta)
  let gaussMixC : ℝ := (Real.exp 2 - 1) / gaussMixRho
  let InCone2 : (ℝ → ℝ) → Prop := fun g => (∀ x ∈ Icc (0 : ℝ) 1, 0 < g x) ∧ Measurable g ∧ (∫ x, g x ∂gaussMeasure = 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, g x ≤ Real.exp (2 * |x - y|) * g y
  let gaussInvDensity : ℝ → ℝ := fun x => Real.log 2 * (1 + x)
  let cylSet : List ℕ → Set ℝ := fun w => cylMap w '' Ioo (0 : ℝ) 1
  let truncNegLog : ℝ → ℝ → ℝ := fun L x => 1 + min (-Real.log x) L
  let eChar : ℤ → ℝ → ℂ := fun k u => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))
  let fcoeff : (ℝ → ℂ) → ℤ → ℂ := fun g k => ∫ u in (0 : ℝ)..1, g u * eChar (-k) u
  let fejerKernel : ℕ → ℝ → ℝ := fun K x => (1 / (K : ℝ)) * ‖∑ j ∈ Finset.range K, eChar (j : ℤ) x‖ ^ 2
  let periodicBump : ℝ → ℝ → ℝ := fun δ t => max 0 (min 1 ((2 * δ - min (Int.fract t) (1 - Int.fract t)) / δ))
  let rLow : ℕ → ℕ := fun n => Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)))
  let rHigh : ℕ → ℕ := fun n => Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) + (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := ostrowski_bundle
  obtain ⟨_, _t_reciprocity_bundle_1, _, _, _t_reciprocity_bundle_4, _⟩ := reciprocity_bundle
  have sawSum_reciprocity_iter : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α)
    (n : ℕ), ∀ K : ℕ,
    sawSum α n =
      (∑ j ∈ range K, (-1 : ℝ) ^ j * recTerm α n j) +
        (-1 : ℝ) ^ K * sawSum (cfAlpha α K) (recN α n K) := _t_reciprocity_bundle_1
  have recTerm_sub_main_abs_le : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n j : ℕ), |recTerm α n j -
      (1 / 2 : ℝ) * (cfDigit α j : ℝ) *
        Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j))| ≤ 4 := _t_reciprocity_bundle_4
  obtain ⟨_, _, _t_gauss_map_bundle_2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _t_gauss_map_bundle_26, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := gauss_map_bundle
  have gaussMap_iter_eq_cfAlpha : ∀ (α : ℝ), ∀ k : ℕ, gaussMap^[k] α = cfAlpha α k := _t_gauss_map_bundle_2
  have measurable_gaussMap : Measurable gaussMap := _t_gauss_map_bundle_26
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _t_gauss_mixing_bundle_16, _, _, _, _, _, _, _⟩ := gauss_mixing_bundle
  have volume_digit_gt : ∀ (j : ℕ) {L : ℝ} (hL : 1 ≤ L), (volume.restrict (Ioo (0 : ℝ) 1)).real {α | L < (cfDigit α j : ℝ)} ≤
      Real.exp 2 / (Real.log 2 * L) := _t_gauss_mixing_bundle_16
  obtain ⟨_t_fourier_tools_bundle_0, _, _, _, _t_fourier_tools_bundle_4, _, _, _, _, _, _, _, _, _, _⟩ := fourier_tools_bundle
  have eChar_norm : ∀ (k : ℤ) (u : ℝ), ‖eChar k u‖ = 1 := _t_fourier_tools_bundle_0
  have eChar_continuous : ∀ (k : ℤ), Continuous (eChar k) := _t_fourier_tools_bundle_4
  obtain ⟨_t_tail_helpers_bundle_0, _t_tail_helpers_bundle_1, _t_tail_helpers_bundle_2, _, _, _t_tail_helpers_bundle_5, _t_tail_helpers_bundle_6, _t_tail_helpers_bundle_7⟩ := tail_helpers_bundle
  have ae_irrational_Ioo : ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)), Irrational α := _t_tail_helpers_bundle_0
  have eChar_sub_norm_le : ∀ (x y : ℝ), ‖eChar 1 x - eChar 1 y‖ ≤ 2 * Real.pi * |x - y| := _t_tail_helpers_bundle_1
  have measurable_cfDigit : ∀ (j : ℕ), Measurable (fun α : ℝ => cfDigit α j) := _t_tail_helpers_bundle_2
  have measurable_recN : ∀ (n : ℕ), ∀ j : ℕ, Measurable (fun α : ℝ => recN α n j) := _t_tail_helpers_bundle_5
  have measurable_recTerm : ∀ (n j : ℕ), Measurable (fun α : ℝ => recTerm α n j) := _t_tail_helpers_bundle_6
  have measurable_sawSum : ∀ (n : ℕ), Measurable (fun α : ℝ => sawSum α n) := _t_tail_helpers_bundle_7
  let f : ℝ → ℕ → ℝ := fun α n => (1 / Real.log n) * ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / 2 - Int.fract (α * k))
  let γ : ℝ≥0 := ⟨(2 * Real.pi)⁻¹, by positivity⟩
  intro t
  have hγ_pos : 0 < γ := by show (0 : ℝ) < (2 * Real.pi)⁻¹; positivity
  rw [charFun_cauchyMeasure_zero hγ_pos t]
  rw [show -((γ : ℝ) : ℂ) * ((|t| : ℝ) : ℂ) = -(((|t| : ℝ) : ℂ) / (2 * Real.pi)) by
    change -(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((|t| : ℝ) : ℂ) = _; push_cast; ring]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set η₀ : ℝ := δ / (32 * (|t| + 1))
  have hη₀ : 0 < η₀ := by positivity
  set ε_max : ℝ := min (1 / 4) (δ / (8 * (t ^ 2 + 1)))
  have hε_max : 0 < ε_max := lt_min (by norm_num) (by positivity)
  obtain ⟨M, ε, hM1, hε_pos, hε2, hε_lt_max, hmed⟩ :=
    h1 (η₀ := η₀) (δ := δ / 32) (ε_max := ε_max) hη₀ (by positivity) hε_max
  have hsmall := h2 hM1 (η₀ := η₀) (δ := δ / 32) hη₀ (by positivity)
  have htail := (h3 hη₀).eventually (gt_mem_nhds (by positivity : 0 < δ / 32))
  have hlarge := h4 (t := t) hε_pos hε2 (by positivity : 0 < δ / 4)
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmid_one : ∀ᶠ n : ℕ in atTop,
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
          η₀ < |(1 / Real.log (n : ℝ)) * ((-1 : ℝ) ^ (rLow n) * recTerm α n (rLow n))|} < δ / 32 := by
    set C_d : ℝ := Real.exp 2 / Real.log 2
    have hinv : Tendsto (fun n : ℕ => C_d / (η₀ * Real.log (n : ℝ))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using (tendsto_inv_atTop_zero.comp hlog_top).const_mul (C_d / η₀)
    filter_upwards [hlog_top.eventually_ge_atTop (max 2 (8 / η₀)),
      hinv.eventually (gt_mem_nhds (by positivity : 0 < δ / 32))] with n hx hbd
    set x := Real.log (n : ℝ)
    have hx_pos : 0 < x := by linarith [(le_max_left 2 (8 / η₀)).trans hx]
    have h8 : 8 ≤ η₀ * x := by
      have := (div_le_iff₀ hη₀).mp ((le_max_right 2 (8 / η₀)).trans hx); linarith
    have hsub : {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
        η₀ < |(1 / x) * ((-1 : ℝ) ^ (rLow n) * recTerm α n (rLow n))|} ⊆
        {α : ℝ | η₀ * x < (cfDigit α (rLow n) : ℝ)} := by
      rintro α ⟨hα, hαi, hgt⟩
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / x), abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hgt
      have hrt : |recTerm α n (rLow n)| ≤ (1 / 2 : ℝ) * (cfDigit α (rLow n) : ℝ) + 4 := by
        have h1 := recTerm_sub_main_abs_le hα.1 hα.2 hαi n (rLow n)
        have hf0 := Int.fract_nonneg ((n : ℝ) * convTheta α (rLow n))
        have hf1 := Int.fract_lt_one ((n : ℝ) * convTheta α (rLow n))
        have hm0 : 0 ≤ (1 / 2 : ℝ) * (cfDigit α (rLow n) : ℝ) *
            Int.fract ((n : ℝ) * convTheta α (rLow n)) * (1 - Int.fract ((n : ℝ) * convTheta α (rLow n))) :=
          mul_nonneg (mul_nonneg (by positivity) hf0) (by linarith)
        have hm1 : (1 / 2 : ℝ) * (cfDigit α (rLow n) : ℝ) *
            Int.fract ((n : ℝ) * convTheta α (rLow n)) * (1 - Int.fract ((n : ℝ) * convTheta α (rLow n))) ≤
            (1 / 2 : ℝ) * (cfDigit α (rLow n) : ℝ) := by
          have : Int.fract ((n : ℝ) * convTheta α (rLow n)) * (1 - Int.fract ((n : ℝ) * convTheta α (rLow n))) ≤ 1 := by
            nlinarith
          nlinarith [Nat.cast_nonneg (α := ℝ) (cfDigit α (rLow n))]
        have := (abs_le.mp h1).2; have := (abs_le.mp h1).1
        rw [abs_le]; constructor <;> linarith
      have hgt' : η₀ * x < |recTerm α n (rLow n)| := by
        have := (lt_div_iff₀ hx_pos).mp (by rw [div_eq_mul_inv, mul_comm]; simpa [one_div] using hgt); linarith
      show η₀ * x < (cfDigit α (rLow n) : ℝ)
      linarith
    have hvol := volume_digit_gt (rLow n) (by linarith : 1 ≤ η₀ * x)
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans_lt (hvol.trans_lt ?_)
    simpa [C_d, div_div] using hbd
  have hev : ∀ᶠ n : ℕ in atTop,
      dist (charFun ((volume.restrict (Ioo (0 : ℝ) 1)).map (fun α => f α n)) t)
        (Complex.exp (-(|t| / (2 * Real.pi)))) < δ := by
    filter_upwards [hmed, hsmall, htail, hmid_one, hlarge, hlog_top.eventually_ge_atTop (max 1 ((M : ℝ) / ε))]
      with n hmed_n hsmall_n htail_n hmid_n hlarge_n hx_ge
    set x := Real.log (n : ℝ)
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx_ge
    have hM_le_εx : (M : ℝ) ≤ ε * x := by
      have := (div_le_iff₀ hε_pos).mp ((le_max_right 1 ((M : ℝ) / ε)).trans hx_ge); linarith
    have hx_pos : 0 < x := by linarith
    have hcf_eq : charFun ((volume.restrict (Ioo (0 : ℝ) 1)).map (fun α => f α n)) t =
        ∫ α in Ioo (0 : ℝ) 1, eChar 1 ((t / (2 * Real.pi)) * f α n) := by
      have hm_f : Measurable (fun α : ℝ => f α n) := by
        dsimp [f]; exact (Finset.measurable_sum (Finset.Icc (1 : ℕ) n) fun k _ =>
          measurable_const.sub (measurable_fract.comp (measurable_id.mul_const (k : ℝ)))).const_mul _
      rw [charFun_apply_real, integral_map hm_f.aemeasurable
        ((by fun_prop : Continuous fun y : ℝ => Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)).aestronglyMeasurable)]
      refine integral_congr_ae (Eventually.of_forall fun α => ?_)
      simp only [eChar, Int.cast_one]; congr 1; push_cast
      field_simp [Real.pi_pos.ne']
    rw [dist_eq_norm, hcf_eq]
    let g_large : ℝ → ℝ := fun α =>
      (1 / x) * ∑ j ∈ Finset.range (rLow n),
        (-1 : ℝ) ^ j * (if ε * x < (cfDigit α j : ℝ) then recTerm α n j else 0)
    have hm_f : Measurable (fun α : ℝ => f α n) := by
      dsimp [f]; exact (Finset.measurable_sum (Finset.Icc (1 : ℕ) n) fun k _ =>
        measurable_const.sub (measurable_fract.comp (measurable_id.mul_const (k : ℝ)))).const_mul _
    have hm_d : ∀ j, Measurable (fun α : ℝ => (cfDigit α j : ℝ)) := fun j =>
      (measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_cfDigit j)
    have hm_gl : Measurable g_large :=
      (Finset.measurable_sum _ fun j _ =>
        (Measurable.ite (measurableSet_lt measurable_const (hm_d j)) (measurable_recTerm n j) measurable_const).const_mul _).const_mul _
    have hi_f : IntegrableOn (fun α => eChar 1 ((t / (2 * Real.pi)) * f α n)) (Ioo (0 : ℝ) 1) volume :=
      Integrable.of_bound ((eChar_continuous 1).measurable.comp (hm_f.const_mul _)).aestronglyMeasurable 1
        (Eventually.of_forall fun _ => (eChar_norm _ _).le)
    have hi_gl : IntegrableOn (fun α => eChar 1 ((t / (2 * Real.pi)) * g_large α)) (Ioo (0 : ℝ) 1) volume :=
      Integrable.of_bound ((eChar_continuous 1).measurable.comp (hm_gl.const_mul _)).aestronglyMeasurable 1
        (Eventually.of_forall fun _ => (eChar_norm _ _).le)
    let E1 : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
      η₀ < |(1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * (if cfDigit α j ≤ M then recTerm α n j else 0)|}
    let E2 : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
      η₀ < |(1 / x) * ∑ j ∈ Finset.range (rLow n),
        (-1 : ℝ) ^ j * (if M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ ε * x then recTerm α n j else 0)|}
    let E3 : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
      η₀ < (1 / x) * |(∑ j ∈ Finset.Ioc (rLow n) (rHigh n), (-1 : ℝ) ^ j * recTerm α n j) +
        (-1 : ℝ) ^ (rHigh n + 1) * sawSum (cfAlpha α (rHigh n + 1)) (recN α n (rHigh n + 1))|}
    let E4 : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
      η₀ < |(1 / x) * ((-1 : ℝ) ^ (rLow n) * recTerm α n (rLow n))|}
    let E_bad : Set ℝ := (E1 ∪ E2) ∪ (E3 ∪ E4)
    have hm_irr : MeasurableSet {α : ℝ | Irrational α} := by
      have : {α : ℝ | Irrational α} = (Set.range ((↑) : ℚ → ℝ))ᶜ := by ext α; simp [Irrational]
      rw [this]; exact (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet.compl
    have hm_E1 : MeasurableSet E1 := measurableSet_Ioo.inter (hm_irr.inter
      (measurableSet_lt measurable_const (((Finset.measurable_sum _ fun j _ =>
        (Measurable.ite (measurableSet_le (measurable_cfDigit j) measurable_const) (measurable_recTerm n j) measurable_const).const_mul _).const_mul _).abs)))
    have hm_E2 : MeasurableSet E2 := measurableSet_Ioo.inter (hm_irr.inter
      (measurableSet_lt measurable_const (((Finset.measurable_sum _ fun j _ =>
        (Measurable.ite ((measurableSet_lt measurable_const (measurable_cfDigit j)).inter
          (measurableSet_le (hm_d j) measurable_const)) (measurable_recTerm n j) measurable_const).const_mul _).const_mul _).abs)))
    have hm_rem : Measurable (fun α : ℝ => sawSum (cfAlpha α (rHigh n + 1)) (recN α n (rHigh n + 1))) := fun s hs => by
      have h1 : (fun α : ℝ => sawSum (cfAlpha α (rHigh n + 1)) (recN α n (rHigh n + 1))) ⁻¹' s =
          ⋃ m : ℕ, ({α : ℝ | recN α n (rHigh n + 1) = m} ∩
            (fun α : ℝ => sawSum (cfAlpha α (rHigh n + 1)) m) ⁻¹' s) := by
        ext α; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
        exact ⟨fun h => ⟨recN α n (rHigh n + 1), rfl, h⟩, fun ⟨_, hm, h⟩ => hm ▸ h⟩
      rw [h1]
      refine MeasurableSet.iUnion fun m => ((measurable_recN n (rHigh n + 1)) (measurableSet_singleton m)).inter ?_
      have hm_a : Measurable (fun α : ℝ => cfAlpha α (rHigh n + 1)) := by
        have heq : (fun α : ℝ => cfAlpha α (rHigh n + 1)) = gaussMap^[rHigh n + 1] :=
          funext fun α => (gaussMap_iter_eq_cfAlpha α (rHigh n + 1)).symm
        rw [heq]; exact measurable_gaussMap.iterate (rHigh n + 1)
      exact ((measurable_sawSum m).comp hm_a) hs
    have hm_E3 : MeasurableSet E3 := measurableSet_Ioo.inter (hm_irr.inter
      (measurableSet_lt measurable_const (((Finset.measurable_sum _ fun j _ =>
        (measurable_recTerm n j).const_mul _).add (hm_rem.const_mul _)).abs.const_mul _)))
    have hm_E4 : MeasurableSet E4 := measurableSet_Ioo.inter (hm_irr.inter
      (measurableSet_lt measurable_const (((measurable_recTerm n (rLow n)).const_mul _).const_mul _).abs))
    have hE_meas : MeasurableSet E_bad := (hm_E1.union hm_E2).union (hm_E3.union hm_E4)
    have hE_vol : (volume.restrict (Ioo (0 : ℝ) 1)).real E_bad < δ / 8 := by
      have hm1 := measureReal_union_le (μ := volume.restrict (Ioo (0 : ℝ) 1)) (E1 ∪ E2) (E3 ∪ E4)
      have hm2 := measureReal_union_le (μ := volume.restrict (Ioo (0 : ℝ) 1)) E1 E2
      have hm3 := measureReal_union_le (μ := volume.restrict (Ioo (0 : ℝ) 1)) E3 E4
      linarith
    have hdiff_int : ‖(∫ α in Ioo (0 : ℝ) 1, eChar 1 ((t / (2 * Real.pi)) * f α n)) -
        (∫ α in Ioo (0 : ℝ) 1, eChar 1 ((t / (2 * Real.pi)) * g_large α))‖ < 4 * |t| * η₀ + δ / 4 := by
      rw [← integral_sub hi_f hi_gl]
      have hpt : ∀ α ∈ Ioo (0 : ℝ) 1, Irrational α →
          ‖eChar 1 ((t / (2 * Real.pi)) * f α n) - eChar 1 ((t / (2 * Real.pi)) * g_large α)‖ ≤
            4 * |t| * η₀ + E_bad.indicator (fun _ => (2 : ℝ)) α := fun α hα hαi => by
        by_cases hb : α ∈ E_bad
        · rw [Set.indicator_of_mem hb]
          exact (norm_sub_le _ _).trans (by rw [eChar_norm, eChar_norm]; linarith [show 0 ≤ 4 * |t| * η₀ by positivity])
        · rw [Set.indicator_of_notMem hb, add_zero]
          have hnot : α ∉ E1 ∧ α ∉ E2 ∧ α ∉ E3 ∧ α ∉ E4 := by
            simp only [E_bad, Set.mem_union, not_or] at hb; exact ⟨hb.1.1, hb.1.2, hb.2.1, hb.2.2⟩
          have hb1 : |(1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * (if cfDigit α j ≤ M then recTerm α n j else 0)| ≤ η₀ :=
            le_of_not_gt fun hgt => hnot.1 ⟨hα, hαi, hgt⟩
          have hb2 : |(1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * (if M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ ε * x then recTerm α n j else 0)| ≤ η₀ :=
            le_of_not_gt fun hgt => hnot.2.1 ⟨hα, hαi, hgt⟩
          have hb3 : (1 / x) * |(∑ j ∈ Finset.Ioc (rLow n) (rHigh n), (-1 : ℝ) ^ j * recTerm α n j) +
              (-1 : ℝ) ^ (rHigh n + 1) * sawSum (cfAlpha α (rHigh n + 1)) (recN α n (rHigh n + 1))| ≤ η₀ :=
            le_of_not_gt fun hgt => hnot.2.2.1 ⟨hα, hαi, hgt⟩
          have hb4 : |(1 / x) * ((-1 : ℝ) ^ (rLow n) * recTerm α n (rLow n))| ≤ η₀ :=
            le_of_not_gt fun hgt => hnot.2.2.2 ⟨hα, hαi, hgt⟩
          have hr_le : rLow n ≤ rHigh n := Nat.floor_mono (mul_le_mul_of_nonneg_left
            (by linarith [Real.rpow_nonneg hx_pos.le (3 / 4 : ℝ)]) (by positivity))
          have hdecomp : f α n - g_large α =
              (1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * (if cfDigit α j ≤ M then recTerm α n j else 0) +
              (1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * (if M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ ε * x then recTerm α n j else 0) +
              (1 / x) * ((-1 : ℝ) ^ (rLow n) * recTerm α n (rLow n)) +
              (1 / x) * ((∑ j ∈ Finset.Ioc (rLow n) (rHigh n), (-1 : ℝ) ^ j * recTerm α n j) +
                (-1 : ℝ) ^ (rHigh n + 1) * sawSum (cfAlpha α (rHigh n + 1)) (recN α n (rHigh n + 1))) -
              (1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j *
                (if cfDigit α j ≤ M ∧ ε * x < (cfDigit α j : ℝ) then recTerm α n j else 0) := by
            have hrec := sawSum_reciprocity_iter hα.1 hα.2 hαi n (rHigh n + 1)
            have hsp : Finset.range (rHigh n + 1) =
                insert (rLow n) (Finset.range (rLow n) ∪ Finset.Ioc (rLow n) (rHigh n)) := by
              ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioc]; omega
            have hnm : rLow n ∉ Finset.range (rLow n) ∪ Finset.Ioc (rLow n) (rHigh n) := by simp
            have hd : Disjoint (Finset.range (rLow n)) (Finset.Ioc (rLow n) (rHigh n)) :=
              Finset.disjoint_left.mpr fun j h1 h2 => by
                have := Finset.mem_range.mp h1; have := (Finset.mem_Ioc.mp h2).1; omega
            rw [show f α n = (1 / x) * sawSum α n from rfl, hrec, hsp,
              Finset.sum_insert hnm, Finset.sum_union hd]
            dsimp [g_large]
            have hsum_id : ∀ j : ℕ,
                recTerm α n j =
                  (if cfDigit α j ≤ M then recTerm α n j else 0) +
                  (if M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ ε * x then recTerm α n j else 0) +
                  (if ε * x < (cfDigit α j : ℝ) then recTerm α n j else 0) -
                  (if cfDigit α j ≤ M ∧ ε * x < (cfDigit α j : ℝ) then recTerm α n j else 0) := fun j => by
              by_cases h1 : cfDigit α j ≤ M <;> by_cases h2 : ε * x < (cfDigit α j : ℝ) <;>
                simp [h1, h2, not_le.mpr, not_lt.mp] <;> ring
            have hrange : ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * recTerm α n j =
                (∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * (if cfDigit α j ≤ M then recTerm α n j else 0)) +
                (∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * (if M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ ε * x then recTerm α n j else 0)) +
                (∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * (if ε * x < (cfDigit α j : ℝ) then recTerm α n j else 0)) -
                (∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * (if cfDigit α j ≤ M ∧ ε * x < (cfDigit α j : ℝ) then recTerm α n j else 0)) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← mul_add, ← mul_add, ← mul_sub, ← hsum_id j]
            rw [hrange]; ring
          refine (eChar_sub_norm_le _ _).trans ?_
          rw [← mul_sub, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi),
            show 2 * Real.pi * (|t| / (2 * Real.pi) * |f α n - g_large α|) = |t| * |f α n - g_large α| by
              field_simp [Real.pi_pos.ne']]
          have hfab : |f α n - g_large α| ≤ 4 * η₀ := by
            rw [hdecomp]
            have hov : (∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j *
                (if cfDigit α j ≤ M ∧ ε * x < (cfDigit α j : ℝ) then recTerm α n j else 0)) = 0 :=
              Finset.sum_eq_zero fun j _ => by
                rw [if_neg fun ⟨h1, h2⟩ => not_le_of_gt h2 ((Nat.cast_le.mpr h1).trans hM_le_εx), mul_zero]
            rw [hov, mul_zero, sub_zero]
            have hb3' : |(1 / x) * ((∑ j ∈ Finset.Ioc (rLow n) (rHigh n), (-1 : ℝ) ^ j * recTerm α n j) +
                (-1 : ℝ) ^ (rHigh n + 1) * sawSum (cfAlpha α (rHigh n + 1)) (recN α n (rHigh n + 1)))| ≤ η₀ := by
              rwa [abs_mul, abs_of_pos (by positivity : 0 < 1 / x)]
            have h1 := abs_add_le ((1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * (if cfDigit α j ≤ M then recTerm α n j else 0) +
                (1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * (if M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ ε * x then recTerm α n j else 0) +
                (1 / x) * ((-1 : ℝ) ^ (rLow n) * recTerm α n (rLow n)))
              ((1 / x) * ((∑ j ∈ Finset.Ioc (rLow n) (rHigh n), (-1 : ℝ) ^ j * recTerm α n j) +
                (-1 : ℝ) ^ (rHigh n + 1) * sawSum (cfAlpha α (rHigh n + 1)) (recN α n (rHigh n + 1))))
            have h2 := abs_add_le ((1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * (if cfDigit α j ≤ M then recTerm α n j else 0) +
                (1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * (if M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ ε * x then recTerm α n j else 0))
              ((1 / x) * ((-1 : ℝ) ^ (rLow n) * recTerm α n (rLow n)))
            have h3 := abs_add_le ((1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * (if cfDigit α j ≤ M then recTerm α n j else 0))
              ((1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * (if M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ ε * x then recTerm α n j else 0))
            linarith only [h1, h2, h3, hb1, hb2, hb3', hb4]
          nlinarith [abs_nonneg t]
      calc ‖∫ α in Ioo (0 : ℝ) 1, (eChar 1 ((t / (2 * Real.pi)) * f α n) - eChar 1 ((t / (2 * Real.pi)) * g_large α))‖
          ≤ ∫ α in Ioo (0 : ℝ) 1, (4 * |t| * η₀ + E_bad.indicator (fun _ => (2 : ℝ)) α) :=
            (norm_integral_le_integral_norm _).trans (setIntegral_mono_ae_restrict (hi_f.sub hi_gl).norm
              ((integrableOn_const (C := 4 * |t| * η₀) (hs := by simp)).add
                ((integrableOn_const (C := (2 : ℝ)) (hs := by simp)).indicator hE_meas))
              (by filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi; exact hpt α hα hαi))
        _ = 4 * |t| * η₀ + 2 * (volume.restrict (Ioo (0 : ℝ) 1)).real E_bad := by
            rw [integral_add (integrableOn_const (C := 4 * |t| * η₀) (hs := by simp))
              ((integrableOn_const (C := (2 : ℝ)) (hs := by simp)).indicator hE_meas),
              setIntegral_const, smul_eq_mul,
              integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm]
            simp [Measure.real, Real.volume_Ioo]; ring
        _ < 4 * |t| * η₀ + δ / 4 := by linarith
    have h4η : 4 * |t| * η₀ < δ / 8 := by
      dsimp [η₀]
      rw [show 4 * |t| * (δ / (32 * (|t| + 1))) = (|t| / (8 * (|t| + 1))) * δ by
        field_simp [(by positivity : |t| + 1 ≠ 0)]; ring]
      have hlt : |t| / (8 * (|t| + 1)) < 1 / 8 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [abs_nonneg t]
      nlinarith [mul_lt_mul_of_pos_right hlt hδ]
    have ht2ε : t ^ 2 * ε < δ / 8 := by
      have h1 : ε < δ / (8 * (t ^ 2 + 1)) := hε_lt_max.trans_le (min_le_right _ _)
      have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < t ^ 2 + 1)
      have h3 : (t ^ 2 + 1) * (δ / (8 * (t ^ 2 + 1))) = δ / 8 := by
        field_simp [(by positivity : t ^ 2 + 1 ≠ 0)]
      nlinarith [sq_nonneg t, hε_pos]
    have hgl_eq : (∫ α in Ioo (0 : ℝ) 1, eChar 1 ((t / (2 * Real.pi)) * g_large α)) =
        ∫ α in Ioo (0 : ℝ) 1, eChar 1 ((t / (2 * Real.pi * x)) *
          ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * (if ε * x < (cfDigit α j : ℝ) then recTerm α n j else 0)) :=
      integral_congr_ae (Eventually.of_forall fun α => by dsimp [g_large]; congr 1; ring)
    calc ‖(∫ α in Ioo (0 : ℝ) 1, eChar 1 ((t / (2 * Real.pi)) * f α n)) - Complex.exp (-(|t| / (2 * Real.pi)))‖
        ≤ ‖(∫ α in Ioo (0 : ℝ) 1, eChar 1 ((t / (2 * Real.pi)) * f α n)) -
              (∫ α in Ioo (0 : ℝ) 1, eChar 1 ((t / (2 * Real.pi)) * g_large α))‖ +
            ‖(∫ α in Ioo (0 : ℝ) 1, eChar 1 ((t / (2 * Real.pi)) * g_large α)) -
              Complex.exp (-(|t| / (2 * Real.pi)))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < (4 * |t| * η₀ + δ / 4) + (t ^ 2 * ε + δ / 4) := add_lt_add hdiff_int (by rw [← hgl_eq, neg_div] at hlarge_n; exact hlarge_n)
      _ < δ := by linarith
  exact eventually_atTop.mp hev

end OMA.R_Erdos1002_erdos_1002_R1_H1_R2
