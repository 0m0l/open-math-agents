import OMAReductions.R_wp_fujita_conjecture_R1_H1_R1
import Mathlib

open OMA.S_wp_fujita_conjecture MeasureTheory Filter
open scoped Topology BigOperators NNReal ENNReal

namespace OsgoodProof

private noncomputable def circleProb : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

private instance instIsProbabilityMeasureCircleProb : IsProbabilityMeasure circleProb := by
  constructor
  simp only [circleProb, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)]
  rw [inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]

private noncomputable def torusMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => circleProb

private instance instIsProbabilityMeasureTorusMeasure (n : ℕ) :
    IsProbabilityMeasure (torusMeasure n) :=
  Measure.pi.instIsProbabilityMeasure _

private lemma integral_circleProb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ θ, g θ ∂circleProb = (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
  simp only [circleProb, integral_smul_measure, ENNReal.toReal_ofReal
    (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)]
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]

private lemma cauchy_integral_1d {c v : ℂ} {R : ℝ} (hR : 0 < R) (hv : ‖v‖ < R) {g : ℂ → ℂ}
    (hcont : ContinuousOn g (Metric.closedBall c R))
    (hdiff : ∀ w ∈ Metric.ball c R, DifferentiableAt ℂ g w) :
    g (c + v) = ∫ θ, (1 - v / circleMap 0 R θ)⁻¹ * g (circleMap c R θ) ∂circleProb := by
  have hmem : c + v ∈ Metric.ball c R := by
    simpa [Metric.mem_ball, dist_eq_norm] using hv
  have hcauchy :=
    Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      Set.countable_empty hmem hcont (fun w hw => hdiff w hw.1)
  rw [← hcauchy, integral_circleProb]
  simp only [circleIntegral, smul_eq_mul, Complex.real_smul]
  have hsplit : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ = ((2 * Real.pi)⁻¹ : ℝ) * Complex.I⁻¹ := by
    push_cast
    rw [mul_inv]
  rw [hsplit, mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [deriv_circleMap]
  have hne0 : circleMap 0 R θ ≠ 0 := circleMap_ne_center hR.ne'
  have hsub : circleMap c R θ - (c + v) = circleMap 0 R θ - v := by
    simp [circleMap]
  rw [hsub]
  have h1 : (1 - v / circleMap 0 R θ)⁻¹ = circleMap 0 R θ * (circleMap 0 R θ - v)⁻¹ := by
    have hrew : 1 - v / circleMap 0 R θ = (circleMap 0 R θ - v) / circleMap 0 R θ := by
      field_simp [hne0]
    rw [hrew, inv_div, div_eq_mul_inv]
  rw [h1]
  have hI : Complex.I⁻¹ * Complex.I = 1 := inv_mul_cancel₀ Complex.I_ne_zero
  calc
    Complex.I⁻¹ * (circleMap 0 R θ * Complex.I * ((circleMap 0 R θ - v)⁻¹ * g (circleMap c R θ)))
        = (Complex.I⁻¹ * Complex.I) *
            (circleMap 0 R θ * (circleMap 0 R θ - v)⁻¹ * g (circleMap c R θ)) := by ring
    _ = circleMap 0 R θ * (circleMap 0 R θ - v)⁻¹ * g (circleMap c R θ) := by rw [hI, one_mul]

private lemma circleMap_mem_closedBall {n : ℕ} (z₀ : Coordinates n) {R : ℝ} (hR : 0 < R)
    (θ : Fin n → ℝ) :
    (fun i => circleMap (z₀ i) R (θ i)) ∈ Metric.closedBall z₀ R := by
  rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]
  intro i
  rw [dist_eq_norm]
  simp [circleMap, abs_of_pos hR]

private lemma continuous_circleMap_comp {n : ℕ} {z₀ : Coordinates n} {R : ℝ} (hR : 0 < R)
    {f : Coordinates n → ℂ} (hcont : ContinuousOn f (Metric.closedBall z₀ R)) :
    Continuous fun θ : Fin n → ℝ => f (fun i => circleMap (z₀ i) R (θ i)) := by
  refine hcont.comp_continuous ?_ (circleMap_mem_closedBall z₀ hR)
  exact continuous_pi fun i => (continuous_circleMap (z₀ i) R).comp (continuous_apply i)

private lemma exists_norm_bound_on_closedBall {n : ℕ} {z₀ : Coordinates n} {R : ℝ}
    {f : Coordinates n → ℂ} (hcont : ContinuousOn f (Metric.closedBall z₀ R)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.closedBall z₀ R, ‖f z‖ ≤ M := by
  have hcomp : IsCompact (Metric.closedBall z₀ R) := isCompact_closedBall z₀ R
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  exact ⟨max M 0, le_max_right _ _, fun z hz => (hM z hz).trans (le_max_left _ _)⟩

private lemma norm_inv_one_sub_div_circleMap_le {v : ℂ} {R : ℝ} (hR : 0 < R) (hv : ‖v‖ < R)
    (θ : ℝ) :
    ‖(1 - v / circleMap 0 R θ)⁻¹‖ ≤ (1 - ‖v‖ / R)⁻¹ := by
  have hnorm : ‖v / circleMap 0 R θ‖ = ‖v‖ / R := by
    rw [norm_div, norm_circleMap_zero, abs_of_pos hR]
  have hlt : ‖v‖ / R < 1 := (div_lt_one hR).2 hv
  have hpos : 0 < 1 - ‖v‖ / R := sub_pos.mpr hlt
  have hlow : 1 - ‖v‖ / R ≤ ‖1 - v / circleMap 0 R θ‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (v / circleMap 0 R θ)
    rw [norm_one, hnorm] at htri
    exact htri
  rw [norm_inv]
  exact inv_anti₀ hpos hlow

private lemma continuous_inv_one_sub_div_circleMap {v : ℂ} {R : ℝ} (hR : 0 < R) (hv : ‖v‖ < R) :
    Continuous fun θ : ℝ => (1 - v / circleMap 0 R θ)⁻¹ := by
  have hne0 : ∀ θ : ℝ, circleMap 0 R θ ≠ 0 := fun θ => circleMap_ne_center hR.ne'
  have hne1 : ∀ θ : ℝ, 1 - v / circleMap 0 R θ ≠ 0 := by
    intro θ h
    have h1 : ‖v / circleMap 0 R θ‖ = 1 := by
      have : v / circleMap 0 R θ = 1 := (sub_eq_zero.mp h).symm
      rw [this, norm_one]
    rw [norm_div, norm_circleMap_zero, abs_of_pos hR] at h1
    have hlt : ‖v‖ / R < 1 := (div_lt_one hR).2 hv
    linarith
  exact (continuous_const.sub (continuous_const.div (continuous_circleMap 0 R) hne0)).inv₀ hne1

private lemma cauchy_integral_polydisc :
    ∀ (n : ℕ) (z₀ : Coordinates n) {R : ℝ} (_ : 0 < R) {f : Coordinates n → ℂ}
      (_ : ContinuousOn f (Metric.closedBall z₀ R))
      (_ : ∀ z ∈ Metric.closedBall z₀ R, ∀ i : Fin n,
        DifferentiableAt ℂ (fun t : ℂ => f (Function.update z i t)) (z i))
      (v : Coordinates n) (_ : ∀ i : Fin n, ‖v i‖ < R),
      f (z₀ + v) = ∫ θ : Fin n → ℝ,
        (∏ i : Fin n, (1 - v i / circleMap 0 R (θ i))⁻¹) *
          f (fun i => circleMap (z₀ i) R (θ i)) ∂(torusMeasure n)
  | 0, z₀, R, _hR, f, _hcont, _hdiff, v, _hv => by
    have hfun : (fun θ : Fin 0 → ℝ =>
        (∏ i : Fin 0, (1 - v i / circleMap 0 R (θ i))⁻¹) *
          f (fun i => circleMap (z₀ i) R (θ i))) = fun _ => f (z₀ + v) := by
      funext θ
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      exact congrArg f (Subsingleton.elim _ _)
    rw [hfun, integral_const, probReal_univ, one_smul]
  | n + 1, z₀, R, hR, f, hcont, hdiff, v, hv => by
    let z' : Coordinates n := fun i => z₀ i.succ
    let v' : Coordinates n := fun i => v i.succ
    have hcons_zv : Fin.cons (z₀ 0 + v 0) (z' + v') = z₀ + v := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simp [z', v']
    let g : ℂ → ℂ := fun w => f (Fin.cons w (z' + v'))
    have hcons_mem : ∀ w ∈ Metric.closedBall (z₀ 0) R,
        Fin.cons w (z' + v') ∈ Metric.closedBall z₀ R := by
      intro w hw
      rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa [Metric.mem_closedBall] using hw
      · intro j
        simp only [Fin.cons_succ, Pi.add_apply, z', v', dist_eq_norm, add_sub_cancel_left]
        exact (hv j.succ).le
    have hg_cont : ContinuousOn g (Metric.closedBall (z₀ 0) R) := by
      refine hcont.comp ?_ hcons_mem
      exact (continuous_pi fun i => Fin.cases continuous_id (fun _ => continuous_const) i).continuousOn
    have hg_diff : ∀ w ∈ Metric.ball (z₀ 0) R, DifferentiableAt ℂ g w := by
      intro w hw
      have hmem : Fin.cons w (z' + v') ∈ Metric.closedBall z₀ R :=
        hcons_mem w (Metric.ball_subset_closedBall hw)
      have hd := hdiff (Fin.cons w (z' + v')) hmem 0
      have hupd : (fun t : ℂ => f (Function.update (Fin.cons w (z' + v')) 0 t)) = g := by
        funext t
        congr 1
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp [Function.update]
      rw [hupd] at hd
      simpa using hd
    have h1 := cauchy_integral_1d hR (hv 0) hg_cont hg_diff
    rw [show g (z₀ 0 + v 0) = f (z₀ + v) by simp [g, hcons_zv]] at h1
    rw [h1]
    have hinner : ∀ θ₀ : ℝ,
        g (circleMap (z₀ 0) R θ₀) = ∫ θ' : Fin n → ℝ,
          (∏ i : Fin n, (1 - v' i / circleMap 0 R (θ' i))⁻¹) *
            f (Fin.cons (circleMap (z₀ 0) R θ₀) (fun i => circleMap (z' i) R (θ' i)))
          ∂(torusMeasure n) := by
      intro θ₀
      let w₀ := circleMap (z₀ 0) R θ₀
      have hw₀ : w₀ ∈ Metric.closedBall (z₀ 0) R := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        simp [w₀, circleMap, abs_of_pos hR]
      let f' : Coordinates n → ℂ := fun y => f (Fin.cons w₀ y)
      have hmem' : ∀ y ∈ Metric.closedBall z' R, Fin.cons w₀ y ∈ Metric.closedBall z₀ R := by
        intro y hy
        rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa [Metric.mem_closedBall] using hw₀
        · intro j
          rw [Metric.mem_closedBall, dist_pi_le_iff hR.le] at hy
          simpa [z'] using hy j
      have hf'_cont : ContinuousOn f' (Metric.closedBall z' R) := by
        refine hcont.comp ?_ hmem'
        exact (continuous_pi fun i =>
          Fin.cases continuous_const (fun j => continuous_apply j) i).continuousOn
      have hf'_diff : ∀ y ∈ Metric.closedBall z' R, ∀ i : Fin n,
          DifferentiableAt ℂ (fun t : ℂ => f' (Function.update y i t)) (y i) := by
        intro y hy i
        have hd := hdiff (Fin.cons w₀ y) (hmem' y hy) i.succ
        have hupd : (fun t : ℂ => f (Function.update (Fin.cons w₀ y) i.succ t)) =
            fun t : ℂ => f' (Function.update y i t) := by
          funext t
          congr 1
          ext k
          refine Fin.cases ?_ ?_ k
          · simp [Function.update, (Fin.succ_ne_zero i).symm]
          · intro j
            by_cases hji : j = i
            · subst hji; simp [Function.update]
            · have hne : j.succ ≠ i.succ := fun h => hji (Fin.succ_injective _ h)
              simp [Function.update, hji, hne]
        rw [hupd] at hd
        simpa using hd
      exact cauchy_integral_polydisc n z' hR hf'_cont hf'_diff v' (fun i => hv i.succ)
    simp_rw [hinner, ← integral_const_mul]
    let H : ℝ × (Fin n → ℝ) → ℂ := fun p =>
      (1 - v 0 / circleMap 0 R p.1)⁻¹ *
        ((∏ i : Fin n, (1 - v' i / circleMap 0 R (p.2 i))⁻¹) *
          f (Fin.cons (circleMap (z₀ 0) R p.1) (fun i => circleMap (z' i) R (p.2 i))))
    obtain ⟨M, _hM0, hM⟩ := exists_norm_bound_on_closedBall hcont
    have hH_cont : Continuous H := by
      have h1c : Continuous fun p : ℝ × (Fin n → ℝ) => (1 - v 0 / circleMap 0 R p.1)⁻¹ :=
        (continuous_inv_one_sub_div_circleMap hR (hv 0)).comp continuous_fst
      have h2c : Continuous fun p : ℝ × (Fin n → ℝ) =>
          ∏ i : Fin n, (1 - v' i / circleMap 0 R (p.2 i))⁻¹ :=
        continuous_finsetProd _ fun i _ =>
          (continuous_inv_one_sub_div_circleMap hR (hv i.succ)).comp
            ((continuous_apply i).comp continuous_snd)
      have h3c : Continuous fun p : ℝ × (Fin n → ℝ) =>
          f (Fin.cons (circleMap (z₀ 0) R p.1) (fun i => circleMap (z' i) R (p.2 i))) := by
        refine hcont.comp_continuous ?_ ?_
        · exact continuous_pi fun i => Fin.cases
            ((continuous_circleMap (z₀ 0) R).comp continuous_fst)
            (fun j => (continuous_circleMap (z' j) R).comp
              ((continuous_apply j).comp continuous_snd)) i
        · intro p
          rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]
          intro i
          refine Fin.cases ?_ ?_ i
          · simp [dist_eq_norm, circleMap, abs_of_pos hR]
          · intro j
            simp [dist_eq_norm, circleMap, abs_of_pos hR, z']
      exact h1c.mul (h2c.mul h3c)
    let C : ℝ := (1 - ‖v 0‖ / R)⁻¹ * ((∏ i : Fin n, (1 - ‖v' i‖ / R)⁻¹) * M)
    have hH_int : Integrable H (circleProb.prod (torusMeasure n)) := by
      refine Integrable.of_bound hH_cont.aestronglyMeasurable C (Eventually.of_forall fun p => ?_)
      dsimp only [H]
      rw [norm_mul, norm_mul, norm_prod]
      have hb0 := norm_inv_one_sub_div_circleMap_le hR (hv 0) p.1
      have hb1 : ∏ i : Fin n, ‖(1 - v' i / circleMap 0 R (p.2 i))⁻¹‖ ≤
          ∏ i : Fin n, (1 - ‖v' i‖ / R)⁻¹ :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun i _ => norm_inv_one_sub_div_circleMap_le hR (hv i.succ) (p.2 i))
      have hb2 : ‖f (Fin.cons (circleMap (z₀ 0) R p.1) (fun i => circleMap (z' i) R (p.2 i)))‖ ≤ M := by
        refine hM _ ?_
        rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]
        intro i
        refine Fin.cases ?_ ?_ i
        · simp [dist_eq_norm, circleMap, abs_of_pos hR]
        · intro j
          simp [dist_eq_norm, circleMap, abs_of_pos hR, z']
      have hnn1 : 0 ≤ ∏ i : Fin n, ‖(1 - v' i / circleMap 0 R (p.2 i))⁻¹‖ :=
        Finset.prod_nonneg fun _ _ => norm_nonneg _
      have hnn2 : 0 ≤ (1 - ‖v 0‖ / R)⁻¹ := inv_nonneg.2 (sub_nonneg.2 ((div_le_one hR).2 (hv 0).le))
      have hnn3 : 0 ≤ ∏ i : Fin n, (1 - ‖v' i‖ / R)⁻¹ :=
        Finset.prod_nonneg fun i _ => inv_nonneg.2 (sub_nonneg.2 ((div_le_one hR).2 (hv i.succ).le))
      exact mul_le_mul hb0 (mul_le_mul hb1 hb2 (norm_nonneg _) hnn3) (mul_nonneg hnn1 (norm_nonneg _)) hnn2
    rw [← MeasureTheory.integral_prod H hH_int]
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => circleProb) (0 : Fin (n + 1))
    change ∫ z, H z ∂circleProb.prod (Measure.pi fun _ : Fin n => circleProb) =
      ∫ θ : Fin (n + 1) → ℝ,
        (∏ i : Fin (n + 1), (1 - v i / circleMap 0 R (θ i))⁻¹) *
          f (fun i => circleMap (z₀ i) R (θ i)) ∂Measure.pi fun _ : Fin (n + 1) => circleProb
    rw [← hmp.integral_comp' H]
    congr 1
    funext θ
    have hpi1 : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) θ).1 = θ 0 := rfl
    have hpi2 : ∀ i : Fin n,
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) θ).2 i = θ i.succ :=
      fun _ => rfl
    dsimp only [H]
    simp only [hpi1, hpi2]
    rw [Fin.prod_univ_succ, mul_assoc]
    have harg : (Fin.cons (circleMap (z₀ 0) R (θ 0)) fun i =>
        circleMap (z' i) R (θ i.succ)) = fun i => circleMap (z₀ i) R (θ i) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simp [z']
    rw [harg]

private def multiIndices (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter fun α => ∑ i, α i = d

private lemma mem_multiIndices {n d : ℕ} {α : Fin n → ℕ} :
    α ∈ multiIndices n d ↔ ∑ i, α i = d := by
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hle : α i ≤ ∑ j, α j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma card_multiIndices_le (n d : ℕ) : (multiIndices n d).card ≤ (d + 1) ^ n := by
  calc
    (multiIndices n d).card
        ≤ (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).card :=
          Finset.card_filter_le _ _
    _ = ∏ _ : Fin n, (Finset.range (d + 1)).card := Fintype.card_piFinset _
    _ = (d + 1) ^ n := by simp

private lemma sum_multiIndices_succ {n d : ℕ} (g : (Fin (n + 1) → ℕ) → ℂ) :
    ∑ α ∈ multiIndices (n + 1) d, g α =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal d,
        ∑ α' ∈ multiIndices n kl.2, g (Fin.cons kl.1 α') := by
  trans ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).sigma (fun kl => multiIndices n kl.2),
      g (Fin.cons p.1.1 p.2)
  · refine Finset.sum_bij
      (fun α _ => ⟨(α 0, ∑ i : Fin n, α i.succ), fun i => α i.succ⟩)
      ?_ ?_ ?_ ?_
    · intro α hα
      rw [mem_multiIndices, Fin.sum_univ_succ] at hα
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, mem_multiIndices]
      exact ⟨hα, trivial⟩
    · intro α₁ _ α₂ _ heq
      have h1 : α₁ 0 = α₂ 0 := congrArg (fun p => p.1.1) heq
      have h2 : (fun i : Fin n => α₁ i.succ) = (fun i : Fin n => α₂ i.succ) := by
        simpa using eq_of_heq (Sigma.ext_iff.mp heq).2
      ext i
      refine Fin.cases h1 (fun j => congrFun h2 j) i
    · intro p hp
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, mem_multiIndices] at hp
      refine ⟨Fin.cons p.1.1 p.2, ?_, ?_⟩
      · rw [mem_multiIndices, Fin.sum_univ_succ]
        simp [hp.1, hp.2]
      · refine Sigma.ext ?_ ?_
        · ext
          · simp
          · simp [hp.2]
        · exact heq_of_eq (by ext j; simp)
    · intro α _
      congr 1
      ext i
      refine Fin.cases (by simp) (fun j => by simp) i
  · exact Finset.sum_sigma _ _ _

private lemma hasSum_and_summable_norm_deg_prod_pow {n : ℕ} {u : Fin n → ℂ}
    (hu : ∀ i, ‖u i‖ < 1) :
    (Summable fun d : ℕ => ‖∑ α ∈ multiIndices n d, ∏ i : Fin n, u i ^ α i‖) ∧
    HasSum (fun d : ℕ => ∑ α ∈ multiIndices n d, ∏ i : Fin n, u i ^ α i)
      (∏ i : Fin n, (1 - u i)⁻¹) := by
  induction n with
  | zero =>
    have h0 : ∀ d : ℕ, (∑ α ∈ multiIndices 0 d, ∏ i : Fin 0, u i ^ α i) = if d = 0 then 1 else 0 := by
      intro d
      split_ifs with hd
      · subst hd
        have heq : multiIndices 0 0 = {Fin.elim0} := by
          ext α
          simp [mem_multiIndices, Subsingleton.elim α Fin.elim0]
        simp [heq]
      · have heq : multiIndices 0 d = ∅ := by
          ext α
          simp [mem_multiIndices, Ne.symm hd]
        simp [heq]
    simp_rw [h0]
    refine ⟨?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := {0}) fun d hd => ?_
      have hd0 : d ≠ 0 := Finset.mem_singleton.not.mp hd
      simp [hd0]
    · simp only [Finset.univ_eq_empty, Finset.prod_empty]
      refine hasSum_single 0 fun d hd => ?_
      simp [hd]
  | succ n ih =>
    obtain ⟨hsum_norm', hhas'⟩ := ih (u := fun i : Fin n => u i.succ) (fun i => hu i.succ)
    have hsum_norm0 : Summable fun k : ℕ => ‖u 0 ^ k‖ := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hu 0)
    have hhas0 : HasSum (fun k : ℕ => u 0 ^ k) (1 - u 0)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (hu 0)
    let a : ℕ → ℂ := fun k => u 0 ^ k
    let b : ℕ → ℂ := fun m => ∑ α' ∈ multiIndices n m, ∏ i : Fin n, u i.succ ^ α' i
    have hterm : ∀ d : ℕ,
        (∑ α ∈ multiIndices (n + 1) d, ∏ i : Fin (n + 1), u i ^ α i) =
          ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal d, a kl.1 * b kl.2 := by
      intro d
      rw [sum_multiIndices_succ]
      refine Finset.sum_congr rfl fun kl _ => ?_
      dsimp only [a, b]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α' _ => ?_
      rw [Fin.prod_univ_succ]
      simp
    simp_rw [hterm]
    have hsn := summable_norm_sum_mul_antidiagonal_of_summable_norm (f := a) (g := b)
      hsum_norm0 hsum_norm'
    refine ⟨hsn, ?_⟩
    have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := a) (g := b)
      hsum_norm0 hsum_norm'
    rw [Fin.prod_univ_succ, ← hhas0.tsum_eq, ← hhas'.tsum_eq, htsum]
    exact hsn.of_norm.hasSum

private noncomputable def monomialMap {n d : ℕ} (σ : Fin d → Fin n) :
    ContinuousMultilinearMap ℂ (fun _ : Fin d => Coordinates n) ℂ :=
  (ContinuousMultilinearMap.mkPiRing ℂ (Fin d) (1 : ℂ)).compContinuousLinearMap
    fun j => ContinuousLinearMap.proj (R := ℂ) (σ j)

private lemma norm_monomialMap_le {n d : ℕ} (σ : Fin d → Fin n) : ‖monomialMap σ‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
  simp only [monomialMap, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, mul_one, one_mul, norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => norm_le_pi_norm (v j) (σ j)

private noncomputable def monomialOfMultiIndex {n : ℕ} (d : ℕ) (α : Fin n → ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin d => Coordinates n) ℂ :=
  if h : ∑ i, α i = d then
    monomialMap fun j : Fin d =>
      ((Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, h] :
        Fintype.card ((i : Fin n) × Fin (α i)) = d)).symm j).1
  else 0

private lemma monomialOfMultiIndex_diag {n d : ℕ} {α : Fin n → ℕ} (hα : ∑ i, α i = d)
    (v : Coordinates n) :
    monomialOfMultiIndex d α (fun _ => v) = ∏ i : Fin n, v i ^ α i := by
  have hcard : Fintype.card ((i : Fin n) × Fin (α i)) = d := by
    simp [Fintype.card_sigma, hα]
  let e : ((i : Fin n) × Fin (α i)) ≃ Fin d := Fintype.equivFinOfCardEq hcard
  simp only [monomialOfMultiIndex, dif_pos hα, monomialMap,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, mul_one]
  change ∏ j : Fin d, v (e.symm j).1 = ∏ i : Fin n, v i ^ α i
  rw [Equiv.prod_comp e.symm (fun p : (i : Fin n) × Fin (α i) => v p.1)]
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

private lemma norm_monomialOfMultiIndex_le {n : ℕ} (d : ℕ) (α : Fin n → ℕ) :
    ‖monomialOfMultiIndex d α‖ ≤ 1 := by
  unfold monomialOfMultiIndex
  split_ifs
  · exact norm_monomialMap_le _
  · simp

private noncomputable def cauchyCoeff {n : ℕ} (f : Coordinates n → ℂ) (z₀ : Coordinates n)
    (R : ℝ) (α : Fin n → ℕ) : ℂ :=
  ∫ θ : Fin n → ℝ,
    (∏ i : Fin n, (circleMap 0 R (θ i))⁻¹ ^ α i) *
      f (fun i => circleMap (z₀ i) R (θ i)) ∂(torusMeasure n)

private noncomputable def cauchySeries {n : ℕ} (f : Coordinates n → ℂ) (z₀ : Coordinates n)
    (R : ℝ) : FormalMultilinearSeries ℂ (Coordinates n) ℂ :=
  fun d => ∑ α ∈ multiIndices n d, cauchyCoeff f z₀ R α • monomialOfMultiIndex d α

private lemma norm_cauchyCoeff_le {n : ℕ} {f : Coordinates n → ℂ} {z₀ : Coordinates n}
    {R M : ℝ} (hR : 0 < R) (hM : ∀ z ∈ Metric.closedBall z₀ R, ‖f z‖ ≤ M)
    {d : ℕ} {α : Fin n → ℕ} (hα : ∑ i, α i = d) :
    ‖cauchyCoeff f z₀ R α‖ ≤ M * R⁻¹ ^ d := by
  have hbound : ‖cauchyCoeff f z₀ R α‖ ≤ (M * R⁻¹ ^ d) * (torusMeasure n).real Set.univ := by
    refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun θ => ?_)
    rw [norm_mul, norm_prod]
    have hprod : ∏ i : Fin n, ‖(circleMap 0 R (θ i))⁻¹ ^ α i‖ = R⁻¹ ^ d := by
      simp only [norm_pow, norm_inv, norm_circleMap_zero, abs_of_pos hR]
      rw [Finset.prod_pow_eq_pow_sum, hα]
    rw [hprod, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _ (circleMap_mem_closedBall z₀ hR θ)) (by positivity)
  simpa [probReal_univ] using hbound

private lemma norm_cauchySeries_le {n : ℕ} {f : Coordinates n → ℂ} {z₀ : Coordinates n}
    {R M : ℝ} (hR : 0 < R) (hM0 : 0 ≤ M) (hM : ∀ z ∈ Metric.closedBall z₀ R, ‖f z‖ ≤ M)
    (d : ℕ) :
    ‖cauchySeries f z₀ R d‖ ≤ (d + 1 : ℝ) ^ n * M * R⁻¹ ^ d := by
  calc
    ‖cauchySeries f z₀ R d‖
        ≤ ∑ α ∈ multiIndices n d, ‖cauchyCoeff f z₀ R α • monomialOfMultiIndex d α‖ :=
          norm_sum_le _ _
    _ ≤ ∑ α ∈ multiIndices n d, M * R⁻¹ ^ d := by
          refine Finset.sum_le_sum fun α hα => ?_
          rw [norm_smul]
          calc
            ‖cauchyCoeff f z₀ R α‖ * ‖monomialOfMultiIndex d α‖
                ≤ (M * R⁻¹ ^ d) * 1 := mul_le_mul
                  (norm_cauchyCoeff_le hR hM (mem_multiIndices.mp hα))
                  (norm_monomialOfMultiIndex_le d α) (norm_nonneg _) (by positivity)
            _ = M * R⁻¹ ^ d := mul_one _
    _ = ((multiIndices n d).card : ℝ) * (M * R⁻¹ ^ d) := by simp
    _ ≤ ((d + 1 : ℝ) ^ n) * (M * R⁻¹ ^ d) := by
          gcongr
          exact_mod_cast card_multiIndices_le n d
    _ = (d + 1 : ℝ) ^ n * M * R⁻¹ ^ d := by ring

private lemma summable_succ_pow_mul_geom (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun d : ℕ => (d + 1 : ℝ) ^ n * q ^ d := by
  have hbase : Summable fun d : ℕ => (d : ℝ) ^ n * q ^ d :=
    summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) n (r := q)
      (by rwa [Real.norm_of_nonneg hq0])
  have hshift : Summable fun d : ℕ => ((d + 1 : ℕ) : ℝ) ^ n * q ^ (d + 1) :=
    hbase.comp_injective Nat.succ_injective
  by_cases hq : q = 0
  · subst hq
    refine summable_of_ne_finset_zero (s := {0}) fun d hd => ?_
    have hd0 : d ≠ 0 := Finset.mem_singleton.not.mp hd
    simp [zero_pow hd0]
  · have hmul := hshift.mul_right q⁻¹
    refine hmul.congr fun d => ?_
    push_cast
    rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hq, mul_one]

private lemma bddAbove_succ_pow_mul_geom (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ C : ℝ, ∀ d : ℕ, (d + 1 : ℝ) ^ n * q ^ d ≤ C := by
  have ht : Tendsto (fun d : ℕ => (d + 1 : ℝ) ^ n * q ^ d) atTop (𝓝 0) :=
    (summable_succ_pow_mul_geom n hq0 hq1).tendsto_atTop_zero
  obtain ⟨C, hC⟩ := ht.bddAbove_range
  exact ⟨C, fun d => hC ⟨d, rfl⟩⟩

private lemma analyticAt_of_continuousOn_and_line_diff {n : ℕ} {U : Set (Coordinates n)}
    (hU : IsOpen U) {f : Coordinates n → ℂ} (hcont : ContinuousOn f U)
    (hdiff : ∀ z ∈ U, ∀ v : Coordinates n, DifferentiableAt ℂ (fun t : ℂ => f (z + t • v)) 0)
    {z₀ : Coordinates n} (hz₀ : z₀ ∈ U) :
    AnalyticAt ℂ f z₀ := by
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz₀)
  have hcont_ball : ContinuousOn f (Metric.closedBall z₀ R) := hcont.mono hball
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_on_closedBall hcont_ball
  have hcoord : ∀ z ∈ Metric.closedBall z₀ R, ∀ i : Fin n,
      DifferentiableAt ℂ (fun t : ℂ => f (Function.update z i t)) (z i) := by
    intro z hz i
    have hcomp : DifferentiableAt ℂ
        ((fun s : ℂ => f (z + s • Pi.single i 1)) ∘ fun t : ℂ => t - z i) (z i) :=
      DifferentiableAt.comp
        (g := fun s : ℂ => f (z + s • Pi.single i 1))
        (f := fun t : ℂ => t - z i) (z i)
        (by simpa using hdiff z (hball hz) (Pi.single i 1))
        (differentiableAt_id.sub_const (z i))
    have heq : ((fun s : ℂ => f (z + s • Pi.single i 1)) ∘ fun t : ℂ => t - z i) =
        fun t : ℂ => f (Function.update z i t) := by
      funext t
      simp only [Function.comp_apply]
      congr 1
      ext j
      by_cases hji : j = i
      · subst hji; simp [Pi.single_eq_same, Function.update]
      · simp [Function.update, hji]
    rw [← heq]
    exact hcomp
  let r : ℝ≥0 := ⟨R / 2, by positivity⟩
  have hr_pos : 0 < r := by
    change (0 : ℝ) < R / 2
    linarith
  obtain ⟨C₀, hC₀⟩ := bddAbove_succ_pow_mul_geom n (q := 1 / 2) (by norm_num) (by norm_num)
  have hrad : (r : ℝ≥0∞) ≤ (cauchySeries f z₀ R).radius := by
    refine (cauchySeries f z₀ R).le_radius_of_bound (C₀ * M) fun d => ?_
    have hr_val : (r : ℝ) = R / 2 := rfl
    rw [hr_val]
    calc
      ‖cauchySeries f z₀ R d‖ * (R / 2) ^ d
          ≤ ((d + 1 : ℝ) ^ n * M * R⁻¹ ^ d) * (R / 2) ^ d := by
            gcongr
            exact norm_cauchySeries_le hR hM0 hM d
      _ = ((d + 1 : ℝ) ^ n * (1 / 2 : ℝ) ^ d) * M := by
            have hpow : R⁻¹ ^ d * (R / 2) ^ d = (1 / 2 : ℝ) ^ d := by
              rw [← mul_pow]
              congr 1
              field_simp [hR.ne']
            calc
              (d + 1 : ℝ) ^ n * M * R⁻¹ ^ d * (R / 2) ^ d
                  = (d + 1 : ℝ) ^ n * (R⁻¹ ^ d * (R / 2) ^ d) * M := by ring
              _ = (d + 1 : ℝ) ^ n * (1 / 2 : ℝ) ^ d * M := by rw [hpow]
      _ ≤ C₀ * M := mul_le_mul_of_nonneg_right (hC₀ d) hM0
  refine ⟨cauchySeries f z₀ R, r, ?_⟩
  refine ⟨hrad, ENNReal.coe_pos.2 hr_pos, fun {v} hv => ?_⟩
  have hv_norm : ‖v‖ < R / 2 := by
    rw [Metric.mem_eball, edist_zero_right, enorm_lt_coe] at hv
    exact_mod_cast hv
  have hv_lt : ‖v‖ < R := by linarith
  have hvi : ∀ i : Fin n, ‖v i‖ < R := fun i => (norm_le_pi_norm v i).trans_lt hv_lt
  rw [cauchy_integral_polydisc n z₀ hR hcont_ball hcoord v hvi]
  let F : ℕ → (Fin n → ℝ) → ℂ := fun d θ =>
    (∑ α ∈ multiIndices n d, ∏ i : Fin n, (v i / circleMap 0 R (θ i)) ^ α i) *
      f (fun i => circleMap (z₀ i) R (θ i))
  have hF_int : ∀ d : ℕ, ∫ θ, F d θ ∂(torusMeasure n) = cauchySeries f z₀ R d (fun _ => v) := by
    intro d
    have hF_eq : F d = fun θ => ∑ α ∈ multiIndices n d,
        (∏ i : Fin n, v i ^ α i) *
          ((∏ i : Fin n, (circleMap 0 R (θ i))⁻¹ ^ α i) *
            f (fun i => circleMap (z₀ i) R (θ i))) := by
      funext θ
      dsimp only [F]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [div_eq_mul_inv, mul_pow, Finset.prod_mul_distrib]
      ring
    rw [hF_eq, integral_finsetSum]
    · simp_rw [integral_const_mul]
      simp only [cauchySeries, sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [monomialOfMultiIndex_diag (mem_multiIndices.mp hα), mul_comm]
      rfl
    · intro α hα
      have hc : Continuous fun θ : Fin n → ℝ =>
          (∏ i : Fin n, v i ^ α i) *
            ((∏ i : Fin n, (circleMap 0 R (θ i))⁻¹ ^ α i) *
              f (fun i => circleMap (z₀ i) R (θ i))) := by
        refine continuous_const.mul (Continuous.mul ?_ (continuous_circleMap_comp hR hcont_ball))
        refine continuous_finsetProd _ fun i _ => ?_
        exact (((continuous_circleMap 0 R).comp (continuous_apply i)).inv₀
          fun θ => circleMap_ne_center hR.ne').pow _
      refine Integrable.of_bound hc.aestronglyMeasurable
        (‖∏ i : Fin n, v i ^ α i‖ * (R⁻¹ ^ d * M)) (Eventually.of_forall fun θ => ?_)
      rw [norm_mul, norm_mul]
      have hprod : ‖∏ i : Fin n, (circleMap 0 R (θ i))⁻¹ ^ α i‖ = R⁻¹ ^ d := by
        rw [norm_prod]
        simp only [norm_pow, norm_inv, norm_circleMap_zero, abs_of_pos hR]
        rw [Finset.prod_pow_eq_pow_sum, mem_multiIndices.mp hα]
      rw [hprod]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hM _ (circleMap_mem_closedBall z₀ hR θ)) (by positivity))
        (norm_nonneg _)
  simp_rw [← hF_int]
  let bound : ℕ → (Fin n → ℝ) → ℝ := fun d _ => (d + 1 : ℝ) ^ n * (‖v‖ / R) ^ d * M
  refine MeasureTheory.hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
  · intro d
    have hc : Continuous (F d) := by
      refine Continuous.mul ?_ (continuous_circleMap_comp hR hcont_ball)
      refine continuous_finsetSum _ fun α _ => continuous_finsetProd _ fun i _ => ?_
      exact (continuous_const.div ((continuous_circleMap 0 R).comp (continuous_apply i))
        fun θ => circleMap_ne_center hR.ne').pow _
    exact hc.aestronglyMeasurable
  · intro d
    refine Eventually.of_forall fun θ => ?_
    dsimp only [F, bound]
    rw [norm_mul]
    have hsum : ‖∑ α ∈ multiIndices n d, ∏ i : Fin n, (v i / circleMap 0 R (θ i)) ^ α i‖ ≤
        (d + 1 : ℝ) ^ n * (‖v‖ / R) ^ d := by
      calc
        ‖∑ α ∈ multiIndices n d, ∏ i : Fin n, (v i / circleMap 0 R (θ i)) ^ α i‖
            ≤ ∑ α ∈ multiIndices n d, ‖∏ i : Fin n, (v i / circleMap 0 R (θ i)) ^ α i‖ :=
              norm_sum_le _ _
        _ ≤ ∑ α ∈ multiIndices n d, (‖v‖ / R) ^ d := by
              refine Finset.sum_le_sum fun α hα => ?_
              rw [norm_prod]
              calc
                ∏ i : Fin n, ‖(v i / circleMap 0 R (θ i)) ^ α i‖
                    ≤ ∏ i : Fin n, (‖v‖ / R) ^ α i := by
                      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
                      rw [norm_pow, norm_div, norm_circleMap_zero, abs_of_pos hR]
                      gcongr
                      exact norm_le_pi_norm v i
                _ = (‖v‖ / R) ^ d := by
                      rw [Finset.prod_pow_eq_pow_sum, mem_multiIndices.mp hα]
        _ = ((multiIndices n d).card : ℝ) * (‖v‖ / R) ^ d := by simp
        _ ≤ (d + 1 : ℝ) ^ n * (‖v‖ / R) ^ d := by
              gcongr
              exact_mod_cast card_multiIndices_le n d
    exact mul_le_mul hsum (hM _ (circleMap_mem_closedBall z₀ hR θ)) (norm_nonneg _) (by positivity)
  · refine Eventually.of_forall fun _ => ?_
    exact (summable_succ_pow_mul_geom n (div_nonneg (norm_nonneg _) hR.le)
      ((div_lt_one hR).2 hv_lt)).mul_right M
  · change Integrable (fun _ : Fin n → ℝ => ∑' d : ℕ, (d + 1 : ℝ) ^ n * (‖v‖ / R) ^ d * M)
      (torusMeasure n)
    exact integrable_const _
  · refine Eventually.of_forall fun θ => ?_
    have hu : ∀ i : Fin n, ‖v i / circleMap 0 R (θ i)‖ < 1 := by
      intro i
      rw [norm_div, norm_circleMap_zero, abs_of_pos hR]
      exact (div_lt_one hR).2 (hvi i)
    exact (hasSum_and_summable_norm_deg_prod_pow hu).2.mul_right _

end OsgoodProof

theorem OMA.solution : OMA.R_wp_fujita_conjecture_R1_H1_R1.H3 := by
  intro n U hU f hcont hdiff z₀ hz₀
  exact OsgoodProof.analyticAt_of_continuousOn_and_line_diff hU hcont hdiff hz₀
