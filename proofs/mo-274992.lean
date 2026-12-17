import OMAStatements.S_mo_274992
import Mathlib

/-!
Write K q p = a q * b p + R q p with ∫ |R q p| ≤ r < 1. For a fixed function h,
h q = a q * B h + ∫ R q p h p with B h = ∫ b p h p, so if B h = 0 then ‖h‖ ≤ r ‖h‖,
hence h = 0. Thus B f ≠ 0, and h = B f • g - B g • f satisfies
h q = ∫ R q p h p, so h = 0 and g = (B g / B f) • f.
-/

open Set MeasureTheory in
open scoped ZeroAtInfty in
theorem OMA.solution : type_of% @OMA.S_mo_274992.main := by
  intro K a b r hr0 hr1 hb hK hR f g hf hg hf0
  have hRi : ∀ q, IntegrableOn (fun p => K q p - a q * b p) (Ioi 0) :=
    fun q => (hK q).sub (Integrable.const_mul hb (a q))
  have hbd : ∀ (h : C₀(ℝ, ℝ)) p, ‖h p‖ ≤ ‖h‖ := fun h p => h.toBCF.norm_coe_le_norm p
  have hmul : ∀ (u : ℝ → ℝ), IntegrableOn u (Ioi 0) → ∀ h : C₀(ℝ, ℝ),
      IntegrableOn (fun p => u p * h p) (Ioi 0) := fun u hu h =>
    Integrable.mul_bdd hu (map_continuous h).aestronglyMeasurable
      (Filter.Eventually.of_forall (hbd h))
  have hdec : ∀ (h : C₀(ℝ, ℝ)) q, (∫ p in Ioi (0:ℝ), K q p * h p) =
      a q * (∫ p in Ioi (0:ℝ), b p * h p) + ∫ p in Ioi (0:ℝ), (K q p - a q * b p) * h p := by
    intro h q
    rw [← integral_const_mul, ← integral_add (Integrable.const_mul (hmul b hb h) (a q))
      (hmul _ (hRi q) h)]
    congr 1
    funext p
    ring
  have hest : ∀ (h : C₀(ℝ, ℝ)) q,
      |∫ p in Ioi (0:ℝ), (K q p - a q * b p) * h p| ≤ r * ‖h‖ := by
    intro h q
    have h1 : ‖∫ p in Ioi (0:ℝ), (K q p - a q * b p) * h p‖ ≤
        ∫ p in Ioi (0:ℝ), |K q p - a q * b p| * ‖h‖ :=
      norm_integral_le_of_norm_le (Integrable.mul_const (Integrable.abs (hRi q)) ‖h‖)
        (Filter.Eventually.of_forall fun p => by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hbd h p) (abs_nonneg _))
    rw [integral_mul_const] at h1
    rw [← Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_right (hR q) (norm_nonneg h)]
  have hzero : ∀ (h : C₀(ℝ, ℝ)), (∀ q, |h q| ≤ r * ‖h‖) → h = 0 := by
    intro h hh
    have h1 : ‖h‖ ≤ r * ‖h‖ := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (BoundedContinuousFunction.norm_le (mul_nonneg hr0 (norm_nonneg _))).2
        fun x => hh x
    have h2 : ‖h‖ = 0 := by nlinarith [norm_nonneg h]
    exact norm_eq_zero.1 h2
  have hBf : (∫ p in Ioi (0:ℝ), b p * f p) ≠ 0 := by
    intro h0
    apply hf0
    apply hzero
    intro q
    have e := hf q
    rw [hdec f q, h0, mul_zero, zero_add] at e
    rw [← e]
    exact hest f q
  refine ⟨(∫ p in Ioi (0:ℝ), b p * g p) / (∫ p in Ioi (0:ℝ), b p * f p), ?_⟩
  have hh := hzero ((∫ p in Ioi (0:ℝ), b p * f p) • g - (∫ p in Ioi (0:ℝ), b p * g p) • f)
    (fun q => ?_)
  · rw [sub_eq_zero] at hh
    calc g = (∫ p in Ioi (0:ℝ), b p * f p)⁻¹ • ((∫ p in Ioi (0:ℝ), b p * f p) • g) := by
          rw [smul_smul, inv_mul_cancel₀ hBf, one_smul]
      _ = _ := by rw [hh, smul_smul, div_eq_inv_mul]
  · have e : ((∫ p in Ioi (0:ℝ), b p * f p) • g - (∫ p in Ioi (0:ℝ), b p * g p) • f) q =
        ∫ p in Ioi (0:ℝ), (K q p - a q * b p) *
          (((∫ p in Ioi (0:ℝ), b p * f p) • g - (∫ p in Ioi (0:ℝ), b p * g p) • f) p) := by
      simp only [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply,
        smul_eq_mul]
      have e3 : (∫ p in Ioi (0:ℝ), (K q p - a q * b p) *
          ((∫ p in Ioi (0:ℝ), b p * f p) * g p - (∫ p in Ioi (0:ℝ), b p * g p) * f p)) =
          (∫ p in Ioi (0:ℝ), b p * f p) * (∫ p in Ioi (0:ℝ), (K q p - a q * b p) * g p) -
          (∫ p in Ioi (0:ℝ), b p * g p) * (∫ p in Ioi (0:ℝ), (K q p - a q * b p) * f p) := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_sub (Integrable.const_mul (hmul _ (hRi q) g) _)
            (Integrable.const_mul (hmul _ (hRi q) f) _)]
        congr 1
        funext p
        ring
      rw [e3]
      have e1 := hg q
      have e2 := hf q
      rw [hdec] at e1 e2
      linear_combination (-(∫ p in Ioi (0:ℝ), b p * f p)) * e1 +
        (∫ p in Ioi (0:ℝ), b p * g p) * e2
    rw [e]
    exact hest _ q
