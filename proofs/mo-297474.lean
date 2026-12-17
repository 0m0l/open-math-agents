import OMAStatements.S_mo_297474
import Mathlib

namespace OMA.P_mo_297474

open MeasureTheory Set
open scoped ENNReal

lemma exp_series (t : ℝ) (ht : 0 ≤ t) :
    ∑' k : ℕ, ENNReal.ofReal (t ^ k / k.factorial) = ENNReal.ofReal (Real.exp t) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (Real.summable_pow_div_factorial t),
    Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma moment_eq (μ : Measure ℝ) (g : ℝ → ℝ) (hg : AEMeasurable g μ) (hg0 : ∀ x, 0 ≤ g x) :
    OMA.S_mo_297474.momentSeries μ g = ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ := by
  unfold OMA.S_mo_297474.momentSeries
  rw [← lintegral_tsum]
  · congr 1
    funext x
    exact exp_series (g x) (hg0 x)
  · intro k
    exact ((hg.pow_const k).div_const _).ennreal_ofReal

lemma memLp_iff (μ : Measure ℝ) (h : ℝ → ℝ) (hm : AEStronglyMeasurable h μ) (h0 : ∀ x, 0 ≤ h x)
    (p : ℝ) (hp : 0 < p) :
    MemLp h (ENNReal.ofReal p) μ ↔ ∫⁻ x, ENNReal.ofReal (h x ^ p) ∂μ < ⊤ := by
  unfold MemLp
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  simp only [hm, true_and]
  have : ∀ x, ‖h x‖ₑ ^ p = ENNReal.ofReal (h x ^ p) := fun x => by
    rw [Real.enorm_eq_ofReal (h0 x), ENNReal.ofReal_rpow_of_nonneg (h0 x) hp.le]
  simp only [this]

lemma rpow_rpow_eq (m : ℝ) (hm : 0 < m) (y p : ℝ) : (m ^ y) ^ p = Real.exp (p * Real.log m * y) := by
  rw [← Real.rpow_mul hm.le, Real.rpow_def_of_pos hm]
  congr 1
  ring

lemma memLp_exp_iff (μ : Measure ℝ) (f : ℝ → ℝ) (hf : AEMeasurable f μ) (m : ℝ) (hm : 0 < m)
    (p : ℝ) (hp : 0 < p) :
    MemLp (fun x => m ^ f x) (ENNReal.ofReal p) μ ↔
      ∫⁻ x, ENNReal.ofReal (Real.exp (p * Real.log m * f x)) ∂μ < ⊤ := by
  rw [memLp_iff μ _ ?_ (fun x => (Real.rpow_pos_of_pos hm _).le) p hp]
  · simp only [rpow_rpow_eq m hm]
  · exact (aemeasurable_const.pow hf).aestronglyMeasurable

lemma lint_lt_top_of_le (μ : Measure ℝ) (u v : ℝ → ℝ) (h : ∀ x, u x ≤ v x)
    (hv : ∫⁻ x, ENNReal.ofReal (v x) ∂μ < ⊤) : ∫⁻ x, ENNReal.ofReal (u x) ∂μ < ⊤ :=
  lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h x)) hv

lemma lint_add_lt_top (μ : Measure ℝ) (u v : ℝ → ℝ) (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x)
    (hu : AEMeasurable u μ)
    (hu' : ∫⁻ x, ENNReal.ofReal (u x) ∂μ < ⊤) (hv' : ∫⁻ x, ENNReal.ofReal (v x) ∂μ < ⊤) :
    ∫⁻ x, ENNReal.ofReal (u x + v x) ∂μ < ⊤ := by
  have : ∀ x, ENNReal.ofReal (u x + v x) = ENNReal.ofReal (u x) + ENNReal.ofReal (v x) :=
    fun x => ENNReal.ofReal_add (hu0 x) (hv0 x)
  simp only [this]
  rw [lintegral_add_left' hu.ennreal_ofReal]
  exact ENNReal.add_lt_top.2 ⟨hu', hv'⟩

lemma memLp_top_iff' (μ : Measure ℝ) (f : ℝ → ℝ) (hf : AEMeasurable f μ) (m : ℝ) (hm : 0 < m) :
    MemLp (fun x => m ^ f x) ⊤ μ ↔ ∃ C : ℝ, ∀ᵐ x ∂μ, Real.log m * f x ≤ C := by
  constructor
  · intro h
    have hb := h.2
    have hae := ae_le_eLpNormEssSup (f := fun x => m ^ f x) (μ := μ)
    refine ⟨Real.log ((eLpNorm (fun x => m ^ f x) ⊤ μ).toReal + 1), ?_⟩
    filter_upwards [hae] with x hx
    rw [eLpNorm_exponent_top] at hb
    have hpos : 0 < m ^ f x := Real.rpow_pos_of_pos hm _
    have h1 : m ^ f x ≤ (eLpNormEssSup (fun x => m ^ f x) μ).toReal := by
      have := ENNReal.toReal_mono hb.ne hx
      rwa [Real.enorm_eq_ofReal hpos.le, ENNReal.toReal_ofReal hpos.le] at this
    rw [eLpNorm_exponent_top]
    have h2 : Real.log m * f x = Real.log (m ^ f x) := by
      rw [Real.log_rpow hm]; ring
    rw [h2]
    exact Real.log_le_log hpos (by linarith)
  · rintro ⟨C, hC⟩
    refine memLp_top_of_bound (aemeasurable_const.pow hf).aestronglyMeasurable (Real.exp C) ?_
    filter_upwards [hC] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hm _), Real.rpow_def_of_pos hm]
    exact Real.exp_le_exp.2 hx

lemma bound_of_memLp_top (μ : Measure ℝ) (f : ℝ → ℝ) (h : MemLp f ⊤ μ) :
    ∃ C : ℝ, ∀ᵐ x ∂μ, |f x| ≤ C := by
  have hb := h.2
  rw [eLpNorm_exponent_top] at hb
  refine ⟨(eLpNormEssSup f μ).toReal, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  have := ENNReal.toReal_mono hb.ne hx
  rwa [toReal_enorm, Real.norm_eq_abs] at this

end OMA.P_mo_297474

open MeasureTheory Set OMA.P_mo_297474 in
theorem OMA.solution : type_of% @OMA.S_mo_297474.main := by
  intro a b f μ hf
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by simp)
  have hfin : ∀ c : ℝ, ∫⁻ x, ENNReal.ofReal c ∂μ < ⊤ := fun c => by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
  refine ⟨fun p hp => ⟨fun m hm => ?_, ?_⟩, fun m hm => memLp_top_iff' μ f hf m hm, ?_⟩
  · rw [memLp_exp_iff μ f hf m hm p hp,
      moment_eq μ _ (aemeasurable_const.max (hf.const_mul _)) (fun x => le_max_left _ _)]
    constructor
    · intro h
      apply lint_lt_top_of_le μ _ (fun x => 1 + Real.exp (p * Real.log m * f x))
      · intro x
        rcases le_total 0 (p * Real.log m * f x) with h0 | h0
        · rw [max_eq_right h0]; linarith
        · rw [max_eq_left h0, Real.exp_zero]; linarith [Real.exp_pos (p * Real.log m * f x)]
      · exact lint_add_lt_top μ _ _ (fun _ => zero_le_one) (fun x => (Real.exp_pos _).le)
          aemeasurable_const (hfin 1) h
    · intro h
      apply lint_lt_top_of_le μ _ _ ?_ h
      intro x
      exact Real.exp_le_exp.2 (le_max_right _ _)
  · constructor
    · intro h c hc
      rw [moment_eq μ _ (hf.abs.const_mul _) (fun x => mul_nonneg hc.le (abs_nonneg _))]
      have h1 := (memLp_exp_iff μ f hf (Real.exp (c / p)) (Real.exp_pos _) p hp).1
        (h _ (Real.exp_pos _))
      have h2 := (memLp_exp_iff μ f hf (Real.exp (-(c / p))) (Real.exp_pos _) p hp).1
        (h _ (Real.exp_pos _))
      simp only [Real.log_exp] at h1 h2
      apply lint_lt_top_of_le μ _ _ ?_ (lint_add_lt_top μ _ _ (fun x => (Real.exp_pos _).le)
        (fun x => (Real.exp_pos _).le) (by fun_prop) h1 h2)
      intro x
      have e1 : p * (c / p) * f x = c * f x := by field_simp
      have e2 : p * -(c / p) * f x = -(c * f x) := by field_simp
      rw [e1, e2]
      rcases le_total 0 (f x) with h0 | h0
      · rw [abs_of_nonneg h0]; linarith [Real.exp_pos (-(c * f x))]
      · rw [abs_of_nonpos h0, mul_neg]; linarith [Real.exp_pos (c * f x)]
    · intro h m hm
      rw [memLp_exp_iff μ f hf m hm p hp]
      have hc : 0 < |p * Real.log m| + 1 := by positivity
      have := h _ hc
      rw [moment_eq μ _ (hf.abs.const_mul _) (fun x => mul_nonneg hc.le (abs_nonneg _))] at this
      apply lint_lt_top_of_le μ _ _ ?_ this
      intro x
      apply Real.exp_le_exp.2
      have h1 : p * Real.log m * f x ≤ |p * Real.log m| * |f x| := by
        rw [← abs_mul]; exact le_abs_self _
      nlinarith [abs_nonneg (f x)]
  · constructor
    · intro h
      obtain ⟨C1, h1⟩ := (memLp_top_iff' μ f hf (Real.exp 1) (Real.exp_pos _)).1
        (h _ (Real.exp_pos _))
      obtain ⟨C2, h2⟩ := (memLp_top_iff' μ f hf (Real.exp (-1)) (Real.exp_pos _)).1
        (h _ (Real.exp_pos _))
      refine memLp_top_of_bound hf.aestronglyMeasurable (max C1 C2) ?_
      filter_upwards [h1, h2] with x hx1 hx2
      simp only [Real.log_exp] at hx1 hx2
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [le_max_right C1 C2]
      · linarith [le_max_left C1 C2]
    · intro h m hm
      obtain ⟨C, hC⟩ := bound_of_memLp_top μ f h
      rw [memLp_top_iff' μ f hf m hm]
      refine ⟨|Real.log m| * C, ?_⟩
      filter_upwards [hC] with x hx
      have : Real.log m * f x ≤ |Real.log m| * |f x| := by
        rw [← abs_mul]; exact le_abs_self _
      nlinarith [abs_nonneg (Real.log m)]
