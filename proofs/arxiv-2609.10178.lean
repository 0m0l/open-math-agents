import OMAStatements.S_arxiv_2609_10178
import Mathlib

open MeasureTheory

theorem OMA.a2609_ws {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (S g : X → ℝ) (B s0 : ℝ) (hS : ∀ v, 0 ≤ S v) (hSB : ∀ v, S v ≤ B) (hSm : Measurable S)
    (hg : Integrable g μ) (hg2 : Integrable (fun v => g v ^ 2) μ)
    (hs0 : 0 < s0) (hSi : ∫ v, S v ∂μ = s0) :
    (∫ v, S v * g v ∂μ) ^ 2 ≤ s0 * ∫ v, S v * g v ^ 2 ∂μ := by
  have hbd : ∀ᵐ v ∂μ, ‖S v‖ ≤ B := Filter.Eventually.of_forall (fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hS v)]; exact hSB v)
  have i1 : Integrable (fun v => S v * g v ^ 2) μ := hg2.bdd_mul hSm.aestronglyMeasurable hbd
  have i2 : Integrable (fun v => S v * g v) μ := hg.bdd_mul hSm.aestronglyMeasurable hbd
  have i3 : Integrable (fun v => S v * 1) μ :=
    (integrable_const (1 : ℝ)).bdd_mul hSm.aestronglyMeasurable hbd
  set I := ∫ v, S v * g v ∂μ with hI
  set J := ∫ v, S v * g v ^ 2 ∂μ with hJ
  set t := I / s0 with ht
  have hnn : 0 ≤ ∫ v, S v * (g v - t) ^ 2 ∂μ :=
    integral_nonneg (fun v => mul_nonneg (hS v) (sq_nonneg _))
  have hexp : ∫ v, S v * (g v - t) ^ 2 ∂μ = J - 2 * t * I + t ^ 2 * s0 := by
    have e : (fun v => S v * (g v - t) ^ 2) =
        fun v => (S v * g v ^ 2 - (2 * t) * (S v * g v)) + t ^ 2 * (S v * 1) := by
      funext v; ring
    have a1 : ∫ v, (S v * g v ^ 2 - (2 * t) * (S v * g v)) + t ^ 2 * (S v * 1) ∂μ =
        ∫ v, (S v * g v ^ 2 - (2 * t) * (S v * g v)) ∂μ + ∫ v, t ^ 2 * (S v * 1) ∂μ :=
      integral_add (i1.sub (i2.const_mul _)) (i3.const_mul _)
    have a2 : ∫ v, (S v * g v ^ 2 - (2 * t) * (S v * g v)) ∂μ =
        ∫ v, S v * g v ^ 2 ∂μ - ∫ v, (2 * t) * (S v * g v) ∂μ :=
      integral_sub i1 (i2.const_mul _)
    rw [e, a1, a2, integral_const_mul, integral_const_mul]
    simp only [mul_one]
    rw [hSi]
  rw [hexp] at hnn
  have key : J - 2 * t * I + t ^ 2 * s0 = J - I ^ 2 / s0 := by
    rw [ht]; field_simp; ring
  rw [key] at hnn
  have : I ^ 2 / s0 ≤ J := by linarith
  rw [div_le_iff₀ hs0] at this
  linarith

open OMA.S_arxiv_2609_10178 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_10178.main := by
  intro X _ μ _ R c B hc0 hc1 hR hbd hrow hcol f hf hfi hf2 hf0
  have hRu : ∀ u, Measurable (R u) := fun u => hR.comp measurable_prodMk_left
  have hRv : ∀ v, Measurable (fun u => R u v) := fun v => hR.comp measurable_prodMk_right
  have hBnn : ∀ u v, |R u v| ≤ B := fun u v => by
    rw [abs_of_nonneg (by linarith [(hbd u v).1])]; exact (hbd u v).2
  have hconst : ∫ _v : X, c ∂μ = c := by simp
  have hrowS : ∀ u, ∫ v, (R u v - c) ∂μ = 1 - c := by
    intro u
    have hi : Integrable (R u) μ :=
      (integrable_const B).mono' (hRu u).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun v => by rw [Real.norm_eq_abs]; exact hBnn u v))
    rw [integral_sub hi (integrable_const c), hrow u, hconst]
  have hcolS : ∀ v, ∫ u, (R u v - c) ∂μ = 1 - c := by
    intro v
    have hi : Integrable (fun u => R u v) μ :=
      (integrable_const B).mono' (hRv v).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun u => by rw [Real.norm_eq_abs]; exact hBnn u v))
    rw [integral_sub hi (integrable_const c), hcol v, hconst]
  have hpt : ∀ u, (∫ v, R u v * f v ∂μ) ^ 2 ≤ (1 - c) * ∫ v, (R u v - c) * f v ^ 2 ∂μ := by
    intro u
    have hbdS : ∀ᵐ v ∂μ, ‖R u v - c‖ ≤ B := Filter.Eventually.of_forall (fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hbd u v).1])]
      linarith [(hbd u v).2])
    have hI : ∫ v, R u v * f v ∂μ = ∫ v, (R u v - c) * f v ∂μ := by
      have e : (fun v => (R u v - c) * f v) = fun v => R u v * f v - c * f v := by
        funext v; ring
      have i1 : Integrable (fun v => R u v * f v) μ :=
        hfi.bdd_mul (hRu u).aestronglyMeasurable
          (Filter.Eventually.of_forall (fun v => by rw [Real.norm_eq_abs]; exact hBnn u v))
      rw [e, integral_sub i1 (hfi.const_mul c), integral_const_mul, hf0, mul_zero, sub_zero]
    rw [hI]
    exact OMA.a2609_ws μ (fun v => R u v - c) f B (1 - c)
      (fun v => by linarith [(hbd u v).1]) (fun v => by linarith [(hbd u v).2])
      ((hRu u).sub_const c) hfi hf2 (by linarith) (hrowS u)
  have hH : Integrable (Function.uncurry fun u v => (R u v - c) * f v ^ 2) (μ.prod μ) := by
    have h1 : Integrable (fun p : X × X => f p.2 ^ 2) (μ.prod μ) := hf2.comp_snd μ
    exact h1.bdd_mul (hR.sub_const c).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => by
        have h1 := hbd p.1 p.2
        have e : Function.uncurry R p = R p.1 p.2 := rfl
        simp only [e, Real.norm_eq_abs]
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2]))
  have hGi : Integrable (fun u => ∫ v, (R u v - c) * f v ^ 2 ∂μ) μ := hH.integral_prod_left
  have hswap : ∫ u, ∫ v, (R u v - c) * f v ^ 2 ∂μ ∂μ = (1 - c) * ∫ v, f v ^ 2 ∂μ := by
    rw [integral_integral_swap hH]
    rw [← integral_const_mul]
    congr 1
    funext v
    rw [integral_mul_const, hcolS v]
  calc ∫ u, (∫ v, R u v * f v ∂μ) ^ 2 ∂μ
      ≤ ∫ u, (1 - c) * ∫ v, (R u v - c) * f v ^ 2 ∂μ ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun u => sq_nonneg _))
          (hGi.const_mul _) (Filter.Eventually.of_forall hpt)
    _ = (1 - c) * ∫ u, ∫ v, (R u v - c) * f v ^ 2 ∂μ ∂μ := integral_const_mul _ _
    _ = (1 - c) ^ 2 * ∫ v, f v ^ 2 ∂μ := by rw [hswap]; ring
