import OMAStatements.S_mo_414667
import Mathlib

namespace OMA.W251

open MeasureTheory

noncomputable def bmp : ContDiffBump (0 : ℝ × ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

noncomputable def b (y : ℝ × ℝ) : ℝ := bmp y

noncomputable def F (y : ℝ × ℝ) (j : Fin 2) : ℝ := if j = 0 then b y else 0

lemma b_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b := bmp.contDiff

lemma b_supp : HasCompactSupport b := bmp.hasCompactSupport

lemma b_nonneg (y : ℝ × ℝ) : 0 ≤ b y := bmp.nonneg

lemma b_int : Integrable b := bmp.integrable

lemma b_int_pos : 0 < ∫ y, b y := bmp.integral_pos

lemma b_small (y : ℝ × ℝ) (hy : b y ≠ 0) : |y.1| < 1 ∧ |y.2| < 1 := by
  have : y ∈ Function.support bmp := hy
  rw [bmp.support_eq] at this
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at this
  have h := max_lt_iff.mp this
  simp only [Real.norm_eq_abs] at h
  have : bmp.rOut = 1 := rfl
  rw [this] at h
  exact h

lemma b_weak (j : Fin 2) : OMA.S_mo_414667.HasWeakPartial b
    (fun x => fderiv ℝ b x (OMA.S_mo_414667.axis j)) j := by
  intro φ hφ hφc
  have hb1 : ContDiff ℝ 1 b := b_smooth.of_le (by exact_mod_cast le_top)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := b) (g := φ) (v := OMA.S_mo_414667.axis j) ?_ ?_ ?_ ?_ ?_
  · exact h1
  · apply Continuous.integrable_of_hasCompactSupport
    · exact ((hb1.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul hφ.continuous
    · exact (b_supp.fderiv_apply (𝕜 := ℝ) _).mul_right
  · apply Continuous.integrable_of_hasCompactSupport
    · exact hb1.continuous.mul ((hφ1.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    · exact b_supp.mul_right
  · apply Continuous.integrable_of_hasCompactSupport
    · exact hb1.continuous.mul hφ.continuous
    · exact b_supp.mul_right
  · intro x _; exact hb1.differentiable (by norm_num) x
  · intro x _; exact hφ1.differentiable (by norm_num) x

lemma F_W11 : OMA.S_mo_414667.InW11 F := by
  intro i
  fin_cases i
  · refine ⟨by simpa [F] using b_int, fun j => ⟨fun x => fderiv ℝ b x (OMA.S_mo_414667.axis j), ?_, ?_⟩⟩
    · have hb1 : ContDiff ℝ 1 b := b_smooth.of_le (by exact_mod_cast le_top)
      apply Continuous.integrable_of_hasCompactSupport
      · exact (hb1.continuous_fderiv (by norm_num)).clm_apply continuous_const
      · exact b_supp.fderiv_apply (𝕜 := ℝ) _
    · simpa [F] using b_weak j
  · refine ⟨by simp [F], fun j => ⟨fun _ => 0, integrable_zero _ _ _, ?_⟩⟩
    intro φ _ _
    simp [F]

lemma sum_eq (x y : ℝ × ℝ) :
    (∑ j : Fin 2, (OMA.S_mo_414667.coord j (x - y) / OMA.S_mo_414667.radiusSq (x - y)) * F y j)
      = (x.1 - y.1) / ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) * b y := by
  simp [OMA.S_mo_414667.coord, OMA.S_mo_414667.radiusSq, F]

lemma bounds (x y : ℝ × ℝ) (h1 : 2 ≤ x.1) (h2 : 0 ≤ x.2) (h3 : x.2 ≤ x.1) :
    b y / (10 * x.1) ≤ (x.1 - y.1) / ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) * b y ∧
    (x.1 - y.1) / ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) * b y ≤ b y * (2 / x.1) := by
  by_cases hb : b y = 0
  · simp [hb]
  obtain ⟨hy1, hy2⟩ := b_small y hb
  rw [abs_lt] at hy1 hy2
  have hbp := b_nonneg y
  have hu : x.1 / 2 ≤ x.1 - y.1 := by linarith
  have hu0 : 0 < x.1 - y.1 := by linarith
  have hD : 0 < (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by positivity
  have hx : 0 < x.1 := by linarith
  constructor
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hD]
    have hk : (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 ≤ 10 * x.1 * (x.1 - y.1) := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hk hbp]
  · rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hbp
    rw [div_le_div_iff₀ hD hx]
    nlinarith

end OMA.W251

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414667.main) := by
  intro h
  have hp := (h OMA.W251.F OMA.W251.F_W11).1
  have hsq := hp.integrable_sq
  set c : ℝ := (∫ y, OMA.W251.b y) / (20 * Real.pi) with hc
  have hcpos : 0 < c := div_pos OMA.W251.b_int_pos (by positivity)
  have hlow : ∀ x : ℝ × ℝ, 2 ≤ x.1 → 0 ≤ x.2 → x.2 ≤ x.1 →
      c / x.1 ≤ OMA.S_mo_414667.pressure OMA.W251.F x := by
    intro x h1 h2 h3
    unfold OMA.S_mo_414667.pressure
    simp_rw [OMA.W251.sum_eq]
    have hx : 0 < x.1 := by linarith
    have hI : Integrable (fun y => (x.1 - y.1) / ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) *
        OMA.W251.b y) := by
      refine Integrable.mono' (OMA.W251.b_int.mul_const (2 / x.1)) ?_ (ae_of_all _ fun y => ?_)
      · have : Continuous OMA.W251.b := OMA.W251.b_smooth.continuous
        exact (by fun_prop : Measurable fun y : ℝ × ℝ =>
          (x.1 - y.1) / ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) * OMA.W251.b y).aestronglyMeasurable
      · obtain ⟨l, u⟩ := OMA.W251.bounds x y h1 h2 h3
        have : 0 ≤ OMA.W251.b y / (10 * x.1) := div_nonneg (OMA.W251.b_nonneg y) (by positivity)
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact u
    have hm := integral_mono (OMA.W251.b_int.div_const (10 * x.1)) hI
      (fun y => (OMA.W251.bounds x y h1 h2 h3).1)
    rw [integral_div] at hm
    rw [le_div_iff₀ (by positivity), hc]
    calc (∫ y, OMA.W251.b y) / (20 * Real.pi) / x.1 * (2 * Real.pi)
        = (∫ y, OMA.W251.b y) / (10 * x.1) := by field_simp; ring
      _ ≤ _ := hm
  set S : Set (ℝ × ℝ) := {x | 2 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 ≤ x.1} with hS
  have hSm : MeasurableSet S := by
    refine (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))
  set H : ℝ × ℝ → ℝ := S.indicator (fun x => (c / x.1) ^ 2) with hH
  have hHi : Integrable H := by
    refine Integrable.mono' hsq ?_ (ae_of_all _ fun x => ?_)
    · exact ((by fun_prop : Measurable fun x : ℝ × ℝ => (c / x.1) ^ 2).indicator hSm).aestronglyMeasurable
    · rw [hH]
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        obtain ⟨h1, h2, h3⟩ := hx
        have := hlow x h1 h2 h3
        have : 0 ≤ c / x.1 := div_nonneg hcpos.le (by linarith)
        nlinarith
      · rw [Set.indicator_of_notMem hx]; simp; positivity
  have hmarg := hHi.integral_prod_left
  have hcomp : ∀ t : ℝ, 2 < t → (∫ s : ℝ, H (t, s)) = c ^ 2 * t⁻¹ := by
    intro t ht
    have : (fun s : ℝ => H (t, s)) = (Set.Icc 0 t).indicator (fun _ => (c / t) ^ 2) := by
      funext s
      rw [hH]
      by_cases hs : s ∈ Set.Icc 0 t
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem]
        exact ⟨ht.le, hs.1, hs.2⟩
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem]
        rintro ⟨_, h2, h3⟩
        exact hs ⟨h2, h3⟩
    rw [this, integral_indicator_const _ measurableSet_Icc]
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    have : t ≠ 0 := by linarith
    simp only [smul_eq_mul]
    field_simp
    ring
  have hon : IntegrableOn (fun t : ℝ => c ^ 2 * t⁻¹) (Set.Ioi 2) := by
    have := hmarg.integrableOn (s := Set.Ioi 2)
    refine this.congr_fun (fun t ht => hcomp t ht) measurableSet_Ioi
  have hinv : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioi 2) := by
    have : IntegrableOn (fun t : ℝ => (c ^ 2)⁻¹ * (c ^ 2 * t⁻¹)) (Set.Ioi 2) :=
      Integrable.const_mul hon (c ^ 2)⁻¹
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    have : c ^ 2 ≠ 0 := by positivity
    field_simp
  exact not_integrableOn_Ioi_inv hinv
