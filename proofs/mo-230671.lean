import OMAStatements.S_mo_230671
import Mathlib

namespace OMA.P230671

open MeasureTheory

theorem key {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (f : E → ℝ) (hf : Continuous f) (c R : ℝ) (hc : 0 < c)
    (hconv : ∀ z : E, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → f (s • z) ≤ (1 - s) * f 0 + s * f z)
    (hcoer : ∀ z, c * ‖z‖ - R ≤ f z) (t : ℝ) (ht : f 0 + 1 ≤ t) :
    Nonempty ({z | f z = t} ≃ₜ Metric.sphere (0 : E) 1) := by
  have hne : ∀ z ∈ {z | f z = t}, z ≠ 0 := by
    rintro z hz rfl
    simp only [Set.mem_ofPred_eq] at hz
    linarith
  have hnn : ∀ z ∈ {z | f z = t}, ‖z‖ ≠ 0 := fun z hz => norm_ne_zero_iff.mpr (hne z hz)
  let φ : {z | f z = t} → Metric.sphere (0 : E) 1 := fun z =>
    ⟨(‖(z : E)‖)⁻¹ • (z : E), by simp [norm_smul, hnn z z.2]⟩
  have hφc : Continuous φ := by
    apply Continuous.subtype_mk
    exact (Continuous.inv₀ (continuous_norm.comp continuous_subtype_val)
      (fun z => hnn z z.2)).smul continuous_subtype_val
  have hray : ∀ z w : E, f z = t → f w = t → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → z = s • w → z = w := by
    intro z w hz hw s hs0 hs1 hzw
    have h := hconv w s hs0 hs1
    rw [← hzw, hz, hw] at h
    have h2 : (1 - s) * (t - f 0) ≤ 0 := by nlinarith
    have h3 : 1 - s ≤ 0 := by
      by_contra h3
      push Not at h3
      nlinarith
    have : s = 1 := le_antisymm hs1 (by linarith)
    rw [hzw, this, one_smul]
  have hinj : Function.Injective φ := by
    intro z w h
    have h' : (‖(z : E)‖)⁻¹ • (z : E) = (‖(w : E)‖)⁻¹ • (w : E) := congrArg Subtype.val h
    have hz0 := hnn z z.2
    have hw0 := hnn w w.2
    have hzp : 0 < ‖(z : E)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
    have hwp : 0 < ‖(w : E)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
    have e1 : (z : E) = (‖(z : E)‖ / ‖(w : E)‖) • (w : E) := by
      rw [div_eq_mul_inv, mul_smul, ← h', smul_smul, mul_inv_cancel₀ hz0, one_smul]
    have e2 : (w : E) = (‖(w : E)‖ / ‖(z : E)‖) • (z : E) := by
      rw [div_eq_mul_inv, mul_smul, h', smul_smul, mul_inv_cancel₀ hw0, one_smul]
    apply Subtype.ext
    rcases le_total ‖(z : E)‖ ‖(w : E)‖ with hle | hle
    · exact hray z w z.2 w.2 _ (by positivity) ((div_le_one hwp).mpr hle) e1
    · exact (hray w z w.2 z.2 _ (by positivity) ((div_le_one hzp).mpr hle) e2).symm
  have hsurj : Function.Surjective φ := by
    rintro ⟨ω, hω⟩
    have hω1 : ‖ω‖ = 1 := by simpa using hω
    set r1 : ℝ := (|t| + |R|) / c with hr1
    have hr1n : 0 ≤ r1 := by positivity
    have hg : Continuous (fun r : ℝ => f (r • ω)) := hf.comp (continuous_id.smul continuous_const)
    have hmem : t ∈ Set.Icc (f ((0 : ℝ) • ω)) (f (r1 • ω)) := by
      constructor
      · rw [zero_smul]; linarith
      · have := hcoer (r1 • ω)
        rw [norm_smul, hω1, mul_one, Real.norm_eq_abs, abs_of_nonneg hr1n, hr1,
          mul_div_cancel₀ _ hc.ne'] at this
        have a1 := le_abs_self t
        have a2 := le_abs_self R
        linarith
    obtain ⟨r, ⟨hr0, _⟩, hr⟩ := intermediate_value_Icc hr1n hg.continuousOn hmem
    have hrne : r ≠ 0 := by
      rintro rfl
      simp only [zero_smul] at hr
      linarith
    have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrne)
    refine ⟨⟨r • ω, hr⟩, ?_⟩
    apply Subtype.ext
    change (‖r • ω‖)⁻¹ • (r • ω) = ω
    rw [norm_smul, hω1, mul_one, Real.norm_eq_abs, abs_of_pos hrp, smul_smul,
      inv_mul_cancel₀ hrne, one_smul]
  have hcomp : IsCompact {z | f z = t} := by
    apply Metric.isCompact_of_isClosed_isBounded (isClosed_eq hf continuous_const)
    apply (Metric.isBounded_closedBall (x := (0 : E)) (r := (t + R) / c)).subset
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    rw [mem_closedBall_zero_iff, le_div_iff₀ hc]
    have := hcoer z
    linarith
  have : CompactSpace {z | f z = t} := isCompact_iff_compactSpace.mp hcomp
  exact ⟨hφc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hinj, hsurj⟩)⟩

theorem dconv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z a : E) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : dist (s • z) a ≤ (1 - s) * dist 0 a + s * dist z a := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have e : s • z - a = (1 - s) • (0 - a) + s • (z - a) := by
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs0,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s)]

theorem dcoer {E : Type*} [NormedAddCommGroup E] (z a : E) : ‖z‖ - ‖a‖ ≤ dist z a := by
  rw [dist_eq_norm]; exact norm_sub_norm_le z a

theorem three (a b c : EuclideanSpace ℝ (Fin 2)) : ∃ T : ℝ, ∀ t ≥ T,
    Nonempty (OMA.S_mo_230671.levelThree a b c t ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine ⟨dist 0 a + dist 0 b + dist 0 c + 1, fun t ht => ?_⟩
  refine key (fun z => dist z a + dist z b + dist z c) (by fun_prop) 1 ‖a‖ one_pos ?_ ?_ t ht
  · intro z s hs0 hs1
    have h1 := dconv z a s hs0 hs1
    have h2 := dconv z b s hs0 hs1
    have h3 := dconv z c s hs0 hs1
    linarith
  · intro z
    have h1 := dcoer z a
    have h2 : 0 ≤ dist z b := dist_nonneg
    have h3 : 0 ≤ dist z c := dist_nonneg
    linarith

theorem group (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (e : G → EuclideanSpace ℝ (Fin 2)) (he : Continuous e) :
    ∃ T : ℝ, ∀ t ≥ T,
      Nonempty (OMA.S_mo_230671.levelGroup μ e t ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hint : ∀ z : EuclideanSpace ℝ (Fin 2), Integrable (fun g => dist z (e g)) μ := by
    intro z
    exact (continuous_const.dist he).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintn : Integrable (fun g => ‖e g‖) μ :=
    he.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfin : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  have hm : 0 < μ.real Set.univ := by
    rw [measureReal_def]
    apply ENNReal.toReal_pos
    · exact (isOpen_univ.measure_pos μ Set.univ_nonempty).ne'
    · exact (measure_lt_top μ _).ne
  refine ⟨(∫ g, dist 0 (e g) ∂μ) + 1, fun t ht => ?_⟩
  refine key (fun z => ∫ g, dist z (e g) ∂μ) ?_ (μ.real Set.univ) (∫ g, ‖e g‖ ∂μ) hm ?_ ?_ t ht
  · have hl : LipschitzWith (⟨μ.real Set.univ, hm.le⟩ : NNReal)
        (fun z => ∫ g, dist z (e g) ∂μ) := by
      apply LipschitzWith.of_le_add_mul
      intro x y
      have : ∫ g, dist x (e g) ∂μ ≤ ∫ g, (dist y (e g) + dist x y) ∂μ := by
        apply integral_mono (hint x) ((hint y).add (integrable_const _))
        intro g
        have := dist_triangle x y (e g)
        change dist x (e g) ≤ dist y (e g) + dist x y
        linarith
      rw [integral_add (hint y) (integrable_const _), integral_const, smul_eq_mul] at this
      exact this
    exact hl.continuous
  · intro z s hs0 hs1
    have : ∫ g, dist (s • z) (e g) ∂μ ≤
        ∫ g, ((1 - s) * dist 0 (e g) + s * dist z (e g)) ∂μ := by
      apply integral_mono (hint _) (((hint 0).const_mul _).add ((hint z).const_mul _))
      intro g
      exact dconv z (e g) s hs0 hs1
    rw [integral_add ((hint 0).const_mul _) ((hint z).const_mul _), integral_const_mul,
      integral_const_mul] at this
    exact this
  · intro z
    have : ∫ g, (‖z‖ - ‖e g‖) ∂μ ≤ ∫ g, dist z (e g) ∂μ := by
      apply integral_mono ((integrable_const _).sub hintn) (hint z)
      intro g
      exact dcoer z (e g)
    rw [integral_sub (integrable_const _) hintn, integral_const] at this
    simpa using this

end OMA.P230671

theorem OMA.solution : type_of% @OMA.S_mo_230671.main := by
  refine ⟨OMA.P230671.three, ?_⟩
  intro G _ _ _ _ _ _ μ _ e he
  exact OMA.P230671.group G μ e he.continuous
