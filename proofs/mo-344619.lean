import OMAStatements.S_mo_344619
import Mathlib

namespace OMA.W265

open MeasureTheory ProbabilityTheory Set OMA.S_mo_344619
open scoped ENNReal RealInnerProductSpace Pointwise

noncomputable def mu (p : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal p • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1
    + ENNReal.ofReal (1 - 2 * p) • Measure.dirac 2

def Z : Fin 3 → ℝ := ![1, -1, 0]

theorem mu_prob (p : ℝ) (h0 : 0 ≤ p) (h1 : 2 * p ≤ 1) : IsProbabilityMeasure (mu p) := by
  constructor
  simp only [mu, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  rw [show p + p + (1 - 2 * p) = 1 by ring]
  exact ENNReal.ofReal_one

instance fin_smul (r : ℝ) (a : Fin 3) :
    IsFiniteMeasure (ENNReal.ofReal r • Measure.dirac a) := ⟨by simp⟩

theorem int3 (p : ℝ) (h0 : 0 ≤ p) (h1 : 2 * p ≤ 1) (f : Fin 3 → ℝ) :
    ∫ ω, f ω ∂(mu p) = p * f 0 + p * f 1 + (1 - 2 * p) * f 2 := by
  have := mu_prob p h0 h1
  unfold mu
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
  simp only [smul_eq_mul]

theorem mu_compl (p : ℝ) : mu p ({0}ᶜ : Set (Fin 3)) = ENNReal.ofReal p + ENNReal.ofReal (1 - 2 * p) := by
  simp [mu]

noncomputable def N : Seminorm ℝ ℝ := normSeminorm ℝ ℝ

theorem mem_dual (t : ℝ) : t ∈ dualBall N ↔ |t| ≤ 1 := by
  constructor
  · intro h
    have := h 1 (by simp [N])
    simpa using this
  · intro h x hx
    have hx' : |x| ≤ 1 := by simpa [N] using hx
    have : ⟪x, t⟫ = t * x := by simp
    rw [this, abs_mul]
    nlinarith [abs_nonneg t, abs_nonneg x]

theorem sv_one : 1 ≤ supportValue (dualBall N) (1 : ℝ) := by
  unfold supportValue
  refine le_csSup ?_ ⟨1, (mem_dual 1).2 (by simp), by simp⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have := (mem_dual t).1 ht
  simpa using (le_abs_self t).trans this

theorem sv_scale (b : ℝ) (hb : 0 ≤ b) (g : ℝ) :
    supportValue ((b • ContinuousLinearMap.id ℝ ℝ) '' dualBall N) g
      = b * supportValue (dualBall N) g := by
  unfold supportValue
  have : (fun t => ⟪g, t⟫) '' ((b • ContinuousLinearMap.id ℝ ℝ) '' dualBall N)
      = b • ((fun t => ⟪g, t⟫) '' dualBall N) := by
    rw [Set.image_image, ← Set.image_smul, Set.image_image]
    refine Set.image_congr fun t _ => ?_
    simp
    ring
  rw [this, Real.sSup_smul_of_nonneg hb, smul_eq_mul]

theorem width_scale (b : ℝ) (hb : 0 ≤ b) :
    width (b • ContinuousLinearMap.id ℝ ℝ) (dualBall N)
      = b * ∫ g, supportValue (dualBall N) g ∂(stdGaussian ℝ) := by
  unfold width
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  exact sv_scale b hb g

theorem proj_le (p b : ℝ) (h0 : 0 ≤ p) (h1 : 2 * p ≤ 1) (hb : 0 ≤ b) (hbp : b ^ 2 = 2 * p) :
    projectedL2 (mu p) Z (dualBall N) ≤ b := by
  unfold projectedL2
  refine csSup_le ⟨_, ⟨1, (mem_dual 1).2 (by simp), rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have ht' := (mem_dual t).1 ht
  simp only
  rw [int3 p h0 h1]
  have : p * ⟪Z 0, t⟫ ^ 2 + p * ⟪Z 1, t⟫ ^ 2 + (1 - 2 * p) * ⟪Z 2, t⟫ ^ 2 ≤ b ^ 2 := by
    simp [Z]
    have : t ^ 2 ≤ 1 := by nlinarith [abs_nonneg t, sq_abs t]
    nlinarith
  exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq hb)

theorem mgf (p : ℝ) (h0 : 0 ≤ p) (h1 : 2 * p ≤ 1) : MGFBound (mu p) Z := by
  intro lam z
  have := mu_prob p h0 h1
  refine ⟨Integrable.of_finite, ?_⟩
  rw [int3 p h0 h1]
  simp only [Z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have e1 : ⟪(1 : ℝ), z⟫ = z := by simp
  have e2 : ⟪(-1 : ℝ), z⟫ = -z := by simp
  have e3 : ⟪(0 : ℝ), z⟫ = 0 := by simp
  have hc := Real.cosh_le_exp_half_sq (lam * z)
  have hc1 := Real.one_le_cosh (lam * z)
  have hc2 := Real.cosh_eq (lam * z)
  have e4 : lam ^ 2 * ‖z‖ ^ 2 / 2 = (lam * z) ^ 2 / 2 := by
    rw [Real.norm_eq_abs, sq_abs]; ring
  have e5 : Real.exp (lam * -z) = Real.exp (-(lam * z)) := by ring_nf
  simp only [Matrix.tail_cons, Matrix.head_cons] at *
  rw [e1, e2, e3, e4, mul_zero, Real.exp_zero, e5]
  nlinarith

theorem cov (p b : ℝ) (h0 : 0 ≤ p) (h1 : 2 * p ≤ 1) (hb : 0 ≤ b) (hbp : b ^ 2 = 2 * p) :
    IsCovarianceRoot (mu p) Z (b • ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨ContinuousLinearMap.isPositive_id.smul_of_nonneg hb, ?_⟩
  intro x y
  rw [int3 p h0 h1]
  simp [Z]
  linear_combination (x * y) * hbp

end OMA.W265

open MeasureTheory ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344619.main) := by
  rintro ⟨C, hC, hB⟩
  set K : ℝ := ∫ g, OMA.S_mo_344619.supportValue (OMA.S_mo_344619.dualBall OMA.W265.N) g
    ∂(stdGaussian ℝ) with hK
  have hden : 0 < 2 * (2 * C * |K| + 4 * C) := by positivity
  set q : ℝ := min (1 / 2) (1 / (2 * (2 * C * |K| + 4 * C))) with hq
  have hq0 : 0 < q := lt_min (by norm_num) (by positivity)
  have hq1 : q ≤ 1 / 2 := min_le_left _ _
  have hq2 : q * (2 * (2 * C * |K| + 4 * C)) ≤ 1 := by
    have := min_le_right (1 / 2) (1 / (2 * (2 * C * |K| + 4 * C)))
    rw [← hq, le_div_iff₀ hden] at this
    exact this
  have hq4 : q ^ 4 ≤ 1 / 16 := by
    have : q ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [sq_nonneg q]
  have hq4pos : 0 < q ^ 4 := by positivity
  have h0 : (0 : ℝ) ≤ 2 * q ^ 4 := by positivity
  have h1 : 2 * (2 * q ^ 4) ≤ 1 := by linarith
  have hb : (0 : ℝ) ≤ 2 * q ^ 2 := by positivity
  have hbp : (2 * q ^ 2) ^ 2 = 2 * (2 * q ^ 4) := by ring
  have := OMA.W265.mu_prob (2 * q ^ 4) h0 h1
  have key := hB (Fin 3) ℝ (OMA.W265.mu (2 * q ^ 4)) OMA.W265.Z OMA.W265.N
    ((2 * q ^ 2) • ContinuousLinearMap.id ℝ ℝ)
    (by intro x hx; simpa [OMA.W265.N] using hx)
    (measurable_of_finite _) Integrable.of_finite
    (by rw [OMA.W265.int3 _ h0 h1]; simp [OMA.W265.Z])
    (OMA.W265.mgf _ h0 h1) (OMA.W265.cov _ _ h0 h1 hb hbp) (q ^ 4) hq4pos (by linarith)
  rw [OMA.W265.width_scale _ hb, ← hK] at key
  have hproj := OMA.W265.proj_le _ _ h0 h1 hb hbp
  have hlog : Real.sqrt (Real.log (1 / q ^ 4)) ≤ 2 / q := by
    rw [Real.sqrt_le_left (by positivity)]
    have hpos : (0 : ℝ) < 1 / q ^ 2 := by positivity
    have e : (1 / q ^ 4 : ℝ) = (1 / q ^ 2) ^ 2 := by rw [div_pow, one_pow, ← pow_mul]
    rw [e, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hpos
    have e2 : (2 / q) ^ 2 = 4 * (1 / q ^ 2) := by rw [div_pow]; ring
    rw [e2]
    push_cast
    linarith
  have hsq := Real.sqrt_nonneg (Real.log (1 / q ^ 4))
  have hrhs : C * (2 * q ^ 2 * K + Real.sqrt (Real.log (1 / q ^ 4)) *
      OMA.S_mo_344619.projectedL2 (OMA.W265.mu (2 * q ^ 4)) OMA.W265.Z
        (OMA.S_mo_344619.dualBall OMA.W265.N)) < 1 := by
    have a1 : Real.sqrt (Real.log (1 / q ^ 4)) *
        OMA.S_mo_344619.projectedL2 (OMA.W265.mu (2 * q ^ 4)) OMA.W265.Z
        (OMA.S_mo_344619.dualBall OMA.W265.N) ≤ (2 / q) * (2 * q ^ 2) :=
      (mul_le_mul_of_nonneg_left hproj hsq).trans (mul_le_mul_of_nonneg_right hlog hb)
    have a2 : (2 / q) * (2 * q ^ 2) = 4 * q := by field_simp; ring
    have a3 : 2 * q ^ 2 * K ≤ 2 * q * |K| := by
      have : q ^ 2 ≤ q := by nlinarith
      nlinarith [le_abs_self K, abs_nonneg K]
    have a4 : C * (2 * q ^ 2 * K + Real.sqrt (Real.log (1 / q ^ 4)) *
        OMA.S_mo_344619.projectedL2 (OMA.W265.mu (2 * q ^ 4)) OMA.W265.Z
        (OMA.S_mo_344619.dualBall OMA.W265.N)) ≤ C * (2 * q * |K| + 4 * q) :=
      mul_le_mul_of_nonneg_left (by linarith) hC.le
    nlinarith
  have hsub : {ω | OMA.S_mo_344619.supportValue (OMA.S_mo_344619.dualBall OMA.W265.N) (OMA.W265.Z ω)
      ≤ C * (2 * q ^ 2 * K + Real.sqrt (Real.log (1 / q ^ 4)) *
      OMA.S_mo_344619.projectedL2 (OMA.W265.mu (2 * q ^ 4)) OMA.W265.Z
        (OMA.S_mo_344619.dualBall OMA.W265.N))} ⊆ ({0}ᶜ : Set (Fin 3)) := by
    intro ω hω h0'
    rw [Set.mem_singleton_iff] at h0'
    subst h0'
    have h1' : OMA.W265.Z 0 = 1 := rfl
    rw [Set.mem_ofPred_eq, h1'] at hω
    linarith [OMA.W265.sv_one]
  have hfin := key.trans (measure_mono hsub)
  rw [OMA.W265.mu_compl, ← ENNReal.ofReal_add h0 (by linarith),
    ENNReal.ofReal_le_ofReal_iff (by linarith)] at hfin
  linarith
