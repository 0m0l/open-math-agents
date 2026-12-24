import OMAStatements.S_mo_267347
import Mathlib
-- Credit: @pankajarm
open Set MeasureTheory Metric Real

namespace X267

noncomputable def Kf (c : ℝ) : ENNReal :=
  ∫⁻ ρ in Ioi (0:ℝ), {ρ : ℝ | ρ ^ 2 + c < 1}.indicator (fun ρ => ENNReal.ofReal ρ) ρ

lemma disk (c : ℝ) (hc : 0 ≤ c) (P : Set (ℝ × ℝ)) (hP : MeasurableSet P) (I : Set ℝ) (hI : MeasurableSet I)
    (hPI : ∀ ρ : ℝ, 0 < ρ → ∀ φ ∈ Ioo (-π) π, ((ρ * cos φ, ρ * sin φ) ∈ P ↔ φ ∈ I)) :
    volume {p : ℝ × ℝ | 0 < p.1 ^ 2 + p.2 ^ 2 + c ∧ p.1 ^ 2 + p.2 ^ 2 + c < 1 ∧ p ∈ P} =
      Kf c * volume (I ∩ Ioo (-π) π) := by
  set S := {p : ℝ × ℝ | 0 < p.1 ^ 2 + p.2 ^ 2 + c ∧ p.1 ^ 2 + p.2 ^ 2 + c < 1 ∧ p ∈ P}
  have hS : MeasurableSet S := by
    have hm : Measurable (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 + c) := by fun_prop
    exact (measurableSet_lt measurable_const hm).inter
      ((measurableSet_lt hm measurable_const).inter hP)
  have h1 : volume S = ∫⁻ p, S.indicator 1 p := by
    rw [lintegral_indicator_one hS]
  rw [h1, ← lintegral_comp_polarCoord_symm]
  have h2 : ∀ q ∈ polarCoord.target, ENNReal.ofReal q.1 • S.indicator 1 (polarCoord.symm q) =
      {ρ : ℝ | ρ ^ 2 + c < 1}.indicator (fun ρ => ENNReal.ofReal ρ) q.1 * I.indicator 1 q.2 := by
    rintro ⟨ρ, φ⟩ ⟨hρ, hφ⟩
    simp only [mem_Ioi] at hρ
    have hsq : (ρ * cos φ) ^ 2 + (ρ * sin φ) ^ 2 = ρ ^ 2 := by
      have := sin_sq_add_cos_sq φ
      nlinarith
    have hpos : ∀ c', ρ ^ 2 + c' < 1 → 0 ≤ c' → 0 < ρ ^ 2 + c' := fun c' _ h => by positivity
    simp only [polarCoord_symm_apply, smul_eq_mul]
    by_cases hA : ρ ^ 2 + c < 1 <;> by_cases hB : φ ∈ I <;>
      simp [S, indicator, hsq, hA, hB, hPI ρ hρ φ hφ]
    intro h; nlinarith
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet h2]
  have ht : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π := rfl
  rw [ht, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (f := fun ρ => {ρ : ℝ | ρ ^ 2 + c < 1}.indicator (fun ρ => ENNReal.ofReal ρ) ρ)
      (g := fun φ => I.indicator 1 φ)]
  · rw [lintegral_indicator_one hI, Measure.restrict_apply hI]
    rfl
  · exact (Measurable.indicator (by fun_prop) (measurableSet_lt (by fun_prop) measurable_const)).aemeasurable
  · exact (measurable_one.indicator hI).aemeasurable


lemma cube (k : ℕ) (P : Set (ℝ × ℝ)) (hP : MeasurableSet P) (I : Set ℝ) (hI : MeasurableSet I)
    (hPI : ∀ ρ : ℝ, 0 < ρ → ∀ φ ∈ Ioo (-π) π, ((ρ * cos φ, ρ * sin φ) ∈ P ↔ φ ∈ I)) :
    volume {w : Fin (k + 2) → ℝ | 0 < ∑ i, w i ^ 2 ∧ ∑ i, w i ^ 2 < 1 ∧ (w 0, w 1) ∈ P} =
      (∫⁻ r : Fin k → ℝ, Kf (∑ j, r j ^ 2)) * volume (I ∩ Ioo (-π) π) := by
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0
  let e2 := MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0)
  let e3 := (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := Fin k → ℝ)).symm
  have h1 : MeasurePreserving e1 volume volume := volume_preserving_piFinSuccAbove _ 0
  have h2 : MeasurePreserving e2 volume volume :=
    (MeasurePreserving.id volume).prod (volume_preserving_piFinSuccAbove _ 0)
  have h3 : MeasurePreserving e3 volume volume :=
    (measurePreserving_prodAssoc volume volume volume).symm _
  have hΨ := h3.comp (h2.comp h1)
  set G := {q : (ℝ × ℝ) × (Fin k → ℝ) | 0 < q.1.1 ^ 2 + q.1.2 ^ 2 + ∑ j, q.2 j ^ 2 ∧
    q.1.1 ^ 2 + q.1.2 ^ 2 + ∑ j, q.2 j ^ 2 < 1 ∧ q.1 ∈ P}
  have hG : MeasurableSet G := by
    have hm : Measurable (fun q : (ℝ × ℝ) × (Fin k → ℝ) =>
        q.1.1 ^ 2 + q.1.2 ^ 2 + ∑ j, q.2 j ^ 2) := by fun_prop
    exact (measurableSet_lt measurable_const hm).inter
      ((measurableSet_lt hm measurable_const).inter (measurable_fst hP))
  have hT : {w : Fin (k + 2) → ℝ | 0 < ∑ i, w i ^ 2 ∧ ∑ i, w i ^ 2 < 1 ∧ (w 0, w 1) ∈ P} =
      (e3 ∘ e2 ∘ e1) ⁻¹' G := by
    ext w
    have he : (e3 ∘ e2 ∘ e1) w = ((w 0, w 1), fun j => w j.succ.succ) := rfl
    rw [mem_preimage, he]
    simp only [G, Fin.sum_univ_succ, add_assoc]
    rfl
  rw [hT, hΨ.measure_preimage hG.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm hG]
  have hne : volume (I ∩ Ioo (-π) π) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_Ioo_lt_top).ne
  rw [← lintegral_mul_const' _ _ hne]
  congr 1
  funext r
  have := disk (∑ j, r j ^ 2) (by positivity) P hP I hI hPI
  rw [← this]
  rfl


lemma eucl (k : ℕ) (b : OrthonormalBasis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))))
    (P : Set (ℝ × ℝ)) (hP : MeasurableSet P) (I : Set ℝ) (hI : MeasurableSet I)
    (hPI : ∀ ρ : ℝ, 0 < ρ → ∀ φ ∈ Ioo (-π) π, ((ρ * cos φ, ρ * sin φ) ∈ P ↔ φ ∈ I)) :
    volume {v : EuclideanSpace ℝ (Fin (k + 2)) | 0 < ‖v‖ ∧ ‖v‖ < 1 ∧
      (inner ℝ (b 0) v, inner ℝ (b 1) v) ∈ P} =
      (∫⁻ r : Fin k → ℝ, Kf (∑ j, r j ^ 2)) * volume (I ∩ Ioo (-π) π) := by
  have hΦ : MeasurePreserving ((@WithLp.ofLp 2 (Fin (k + 2) → ℝ)) ∘ b.repr)
      volume volume :=
    (PiLp.volume_preserving_ofLp _).comp b.repr.measurePreserving
  rw [← cube k P hP I hI hPI]
  have hT : MeasurableSet {w : Fin (k + 2) → ℝ | 0 < ∑ i, w i ^ 2 ∧ ∑ i, w i ^ 2 < 1 ∧
      (w 0, w 1) ∈ P} := by
    have hm : Measurable (fun w : Fin (k + 2) → ℝ => ∑ i, w i ^ 2) := by fun_prop
    exact (measurableSet_lt measurable_const hm).inter
      ((measurableSet_lt hm measurable_const).inter
        (hP.preimage (by fun_prop)))
  rw [← hΦ.measure_preimage hT.nullMeasurableSet]
  congr 1
  ext v
  simp only [mem_preimage, mem_setOf_eq, Function.comp_apply]
  have hn : ‖v‖ ^ 2 = ∑ i, (b.repr v i) ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    simp
  simp only [OrthonormalBasis.repr_apply_apply] at hn ⊢
  rw [← hn]
  have h0 := norm_nonneg v
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by positivity, by nlinarith, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, h3⟩
    · rcases h0.lt_or_eq with h | h
      · exact h
      · rw [← h] at h1; norm_num at h1
    · nlinarith

end X267

namespace X267
open OMA.S_mo_267347

lemma sph (k : ℕ) (b : OrthonormalBasis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))))
    (P : Set (ℝ × ℝ)) (hP : MeasurableSet P)
    (hPh : ∀ t : ℝ, 0 < t → ∀ u w : ℝ, ((t * u, t * w) ∈ P ↔ (u, w) ∈ P))
    (I : Set ℝ) (hI : MeasurableSet I)
    (hPI : ∀ ρ : ℝ, 0 < ρ → ∀ φ ∈ Ioo (-π) π, ((ρ * cos φ, ρ * sin φ) ∈ P ↔ φ ∈ I)) :
    (volume : Measure (Space (k + 2))).toSphere
      {a : Sphere (k + 2) | (inner ℝ (b 0) (a : Space (k + 2)), inner ℝ (b 1) (a : Space (k + 2))) ∈ P} =
      (Module.finrank ℝ (Space (k + 2)) : ENNReal) *
        ((∫⁻ r : Fin k → ℝ, Kf (∑ j, r j ^ 2)) * volume (I ∩ Ioo (-π) π)) := by
  have hS : MeasurableSet {a : Sphere (k + 2) |
      (inner ℝ (b 0) (a : Space (k + 2)), inner ℝ (b 1) (a : Space (k + 2))) ∈ P} :=
    hP.preimage (by fun_prop)
  rw [Measure.toSphere_apply' _ hS, ← eucl k b P hP I hI hPI]
  congr 2
  ext v
  simp only [Set.mem_smul, mem_image, mem_setOf_eq]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, _, ⟨a, ha, rfl⟩, rfl⟩
    have hna : ‖(a : Space (k + 2))‖ = 1 := by simpa using a.2
    refine ⟨by rw [norm_smul, hna]; simpa [abs_of_pos ht0] using ht0,
      by rw [norm_smul, hna]; simpa [abs_of_pos ht0] using ht1, ?_⟩
    rw [inner_smul_right, inner_smul_right, hPh t ht0]
    exact ha
  · rintro ⟨h0, h1, h2⟩
    refine ⟨‖v‖, ⟨h0, h1⟩, ‖v‖⁻¹ • v, ⟨⟨‖v‖⁻¹ • v, ?_⟩, ?_, rfl⟩, ?_⟩
    · simp [norm_smul, h0.ne']
    · show (inner ℝ (b 0) (‖v‖⁻¹ • v), inner ℝ (b 1) (‖v‖⁻¹ • v)) ∈ P
      rw [inner_smul_right, inner_smul_right, hPh _ (inv_pos.2 h0)]
      exact h2
    · rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]

end X267

namespace X267
open OMA.S_mo_267347

lemma trigH (φ : ℝ) (hφ : φ ∈ Ioo (-π) π) : 0 ≤ cos φ ↔ φ ∈ Icc (-(π / 2)) (π / 2) := by
  obtain ⟨h1, h2⟩ := hφ
  constructor
  · intro h
    by_contra hc
    simp only [mem_Icc, not_and_or, not_le] at hc
    rcases hc with hc | hc
    · have := cos_neg_of_pi_div_two_lt_of_lt (x := -φ) (by linarith) (by linarith)
      rw [cos_neg] at this; linarith
    · have := cos_neg_of_pi_div_two_lt_of_lt (x := φ) hc (by linarith)
      linarith
  · intro h; exact cos_nonneg_of_mem_Icc h

lemma trigW (α φ : ℝ) (ha1 : π / 2 < α) (ha2 : α < 3 * π / 4)
    (hφ : φ ∈ Icc (-(π / 2)) (π / 2)) :
    (cos (φ - α) ≤ 0 ↔ φ ≤ α - π / 2) ∧ (cos (φ - α) < 0 ↔ φ < α - π / 2) := by
  obtain ⟨h1, h2⟩ := hφ
  rw [← cos_neg, neg_sub]
  have hp := pi_pos
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hc
    have := cos_pos_of_mem_Ioo (x := α - φ) ⟨by linarith, by linarith⟩
    linarith
  · rcases h.lt_or_eq with h | h
    · exact (cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)).le
    · rw [show α - φ = π / 2 by linarith, cos_pi_div_two]
  · by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with h' | h'
    · have := cos_pos_of_mem_Ioo (x := α - φ) ⟨by linarith, by linarith⟩
      linarith
    · rw [show α - φ = π / 2 by linarith, cos_pi_div_two] at h
      exact lt_irrefl _ h
  · exact cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)

end X267

namespace X267
open OMA.S_mo_267347

lemma hemi (k : ℕ) (b : OrthonormalBasis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))))
    (x y : Sphere (k + 2)) (α : ℝ) (ha1 : π / 2 < α) (ha2 : α < 3 * π / 4)
    (hx : b 0 = (x : Space (k + 2)))
    (hy : (y : Space (k + 2)) = cos α • b 0 + sin α • b 1) :
    IsProbabilityMeasure (hemisLaw x) ∧
    hemisLaw x {a | inner ℝ (a : Space (k + 2)) (y : Space (k + 2)) ≤ 0} = ENNReal.ofReal (α / π) ∧
    hemisLaw x {a | inner ℝ (a : Space (k + 2)) (y : Space (k + 2)) < 0} = ENNReal.ofReal (α / π) := by
  have hp := pi_pos
  set μ := (volume : Measure (Space (k + 2))).toSphere
  set C := (Module.finrank ℝ (Space (k + 2)) : ENNReal) * (∫⁻ r : Fin k → ℝ, Kf (∑ j, r j ^ 2))
  -- total
  have hU : μ univ = C * ENNReal.ofReal (2 * π) := by
    have := sph k b univ MeasurableSet.univ (by simp) univ MeasurableSet.univ (by simp)
    simp only [mem_univ, setOf_true, univ_inter, Real.volume_Ioo] at this
    rw [this, mul_assoc]; congr 2; ring_nf
  have hU0 : μ univ ≠ 0 := by
    rw [Ne, Measure.measure_univ_eq_zero]; exact Measure.toSphere_ne_zero _
  have hUt : μ univ ≠ ⊤ := measure_ne_top _ _
  have h2p : ENNReal.ofReal (2 * π) ≠ 0 := by simp; positivity
  have hC0 : C ≠ 0 := by
    intro h; apply hU0; rw [hU, h, zero_mul]
  have hCt : C ≠ ⊤ := by
    intro h; apply hUt; rw [hU, h, ENNReal.top_mul h2p]
  -- hemisphere
  set PH : Set (ℝ × ℝ) := {p | 0 ≤ p.1}
  have hH : μ {a : Sphere (k + 2) | (inner ℝ (b 0) (a : Space (k + 2)),
      inner ℝ (b 1) (a : Space (k + 2))) ∈ PH} = C * ENNReal.ofReal π := by
    rw [sph k b PH (measurableSet_le measurable_const measurable_fst)
      (fun t ht u w => by simp [PH, mul_nonneg_iff_of_pos_left ht])
      (Icc (-(π / 2)) (π / 2)) measurableSet_Icc ?_]
    · rw [inter_eq_left.2 (Icc_subset_Ioo (by linarith) (by linarith)), Real.volume_Icc, mul_assoc]
      congr 2; ring_nf
    · intro ρ hρ φ hφ
      simp only [PH, mem_setOf_eq, mul_nonneg_iff_of_pos_left hρ]
      exact trigH φ hφ
  have hHset : cap x (π / 2) = {a : Sphere (k + 2) | (inner ℝ (b 0) (a : Space (k + 2)),
      inner ℝ (b 1) (a : Space (k + 2))) ∈ PH} := by
    ext a; simp [cap, PH, hx, real_inner_comm]
  have hHm : MeasurableSet (cap x (π / 2)) := by
    rw [hHset]; exact (measurableSet_le measurable_const measurable_fst).preimage (by fun_prop)
  have hHμ : μ (cap x (π / 2)) = C * ENNReal.ofReal π := by rw [hHset, hH]
  have hpi0 : ENNReal.ofReal π ≠ 0 := by simp; positivity
  have hprob : IsProbabilityMeasure (hemisLaw x) := by
    refine ProbabilityTheory.cond_isProbabilityMeasure ?_
    rw [hHμ]; exact mul_ne_zero hC0 hpi0
  have hin : ∀ a : Sphere (k + 2), inner ℝ (a : Space (k + 2)) (y : Space (k + 2)) =
      cos α * inner ℝ (b 0) (a : Space (k + 2)) + sin α * inner ℝ (b 1) (a : Space (k + 2)) := by
    intro a
    rw [real_inner_comm, hy, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have key : ∀ (R : ℝ → ℝ → Prop) (J : Set ℝ), MeasurableSet J → J ⊆ Icc (-(π / 2)) (π / 2) →
      volume J = ENNReal.ofReal α →
      MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ R (cos α * p.1 + sin α * p.2) 0} →
      (∀ t : ℝ, 0 < t → ∀ u w : ℝ, (R (cos α * (t * u) + sin α * (t * w)) 0 ↔
        R (cos α * u + sin α * w) 0)) →
      (∀ φ ∈ Icc (-(π / 2)) (π / 2), (R (cos (φ - α)) 0 ↔ φ ∈ J)) →
      hemisLaw x {a | R (inner ℝ (a : Space (k + 2)) (y : Space (k + 2))) 0} =
        ENNReal.ofReal (α / π) := by
    intro R J hJ hJs' hJv hRm hRh hRJ
    have hJs : J ⊆ Ioo (-π) π := hJs'.trans (Icc_subset_Ioo (by linarith) (by linarith))
    have hset : cap x (π / 2) ∩ {a | R (inner ℝ (a : Space (k + 2)) (y : Space (k + 2))) 0} =
        {a : Sphere (k + 2) | (inner ℝ (b 0) (a : Space (k + 2)),
          inner ℝ (b 1) (a : Space (k + 2))) ∈
            {p : ℝ × ℝ | 0 ≤ p.1 ∧ R (cos α * p.1 + sin α * p.2) 0}} := by
      rw [hHset]; ext a; simp only [mem_inter_iff, mem_setOf_eq, PH, hin]
    have hW : μ (cap x (π / 2) ∩ {a | R (inner ℝ (a : Space (k + 2)) (y : Space (k + 2))) 0}) =
        C * ENNReal.ofReal α := by
      rw [hset, sph k b _ hRm ?_ J hJ ?_]
      · rw [inter_eq_left.2 hJs, hJv, mul_assoc]
      · intro t ht u w
        simp only [mem_setOf_eq, mul_nonneg_iff_of_pos_left ht, hRh t ht]
      · intro ρ hρ φ hφ
        simp only [mem_setOf_eq, mul_nonneg_iff_of_pos_left hρ]
        rw [trigH φ hφ]
        have hc : cos α * (ρ * cos φ) + sin α * (ρ * sin φ) = ρ * cos (φ - α) := by
          rw [cos_sub]; ring
        rw [hc]
        constructor
        · rintro ⟨h1, h2⟩
          refine (hRJ φ h1).1 ?_
          have := (hRh ρ hρ (cos φ) (sin φ)).1
          rw [show cos α * (ρ * cos φ) + sin α * (ρ * sin φ) = ρ * cos (φ - α) by
            rw [cos_sub]; ring] at this
          have h3 := this h2
          rwa [show cos α * cos φ + sin α * sin φ = cos (φ - α) by rw [cos_sub]; ring] at h3
        · intro hJφ
          have hφI : φ ∈ Icc (-(π / 2)) (π / 2) := by
            exact hJs' hJφ
          refine ⟨hφI, ?_⟩
          have h3 := (hRJ φ hφI).2 hJφ
          have := (hRh ρ hρ (cos φ) (sin φ)).2
          rw [show cos α * (ρ * cos φ) + sin α * (ρ * sin φ) = ρ * cos (φ - α) by
            rw [cos_sub]; ring,
            show cos α * cos φ + sin α * sin φ = cos (φ - α) by rw [cos_sub]; ring] at this
          exact this h3
    rw [hemisLaw, ProbabilityTheory.cond_apply hHm, hW, hHμ, mul_comm, ← div_eq_mul_inv,
      ENNReal.mul_div_mul_left _ _ hC0 hCt, ENNReal.ofReal_div_of_pos hp]
  refine ⟨hprob, ?_, ?_⟩
  · refine key (· ≤ ·) (Icc (-(π / 2)) (α - π / 2)) measurableSet_Icc
      (Icc_subset_Icc le_rfl (by linarith)) (by rw [Real.volume_Icc]; congr 1; ring) ?_ ?_ ?_
    · exact (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le (f := fun p : ℝ × ℝ => cos α * p.1 + sin α * p.2) (by fun_prop)
          measurable_const)
    · intro t ht u w
      rw [show cos α * (t * u) + sin α * (t * w) = t * (cos α * u + sin α * w) by ring]
      exact ⟨fun h => nonpos_of_mul_nonpos_right h ht, fun h => mul_nonpos_of_nonneg_of_nonpos ht.le h⟩
    · intro φ hφ
      rw [(trigW α φ ha1 ha2 hφ).1]
      simp [hφ.1]
  · refine key (· < ·) (Ico (-(π / 2)) (α - π / 2)) measurableSet_Ico
      (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by linarith)))
      (by rw [Real.volume_Ico]; congr 1; ring) ?_ ?_ ?_
    · exact (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_lt (f := fun p : ℝ × ℝ => cos α * p.1 + sin α * p.2) (by fun_prop)
          measurable_const)
    · intro t ht u w
      rw [show cos α * (t * u) + sin α * (t * w) = t * (cos α * u + sin α * w) by ring]
      exact ⟨fun h => neg_of_mul_neg_right h ht.le, fun h => mul_neg_of_pos_of_neg ht h⟩
    · intro φ hφ
      rw [(trigW α φ ha1 ha2 hφ).2]
      simp [hφ.1]

end X267

namespace X267
open OMA.S_mo_267347

lemma unit_inner {n : ℕ} (z : Sphere n) : inner ℝ (z : Space n) (z : Space n) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z]; norm_num

lemma cov_sub {n m : ℕ} (y : Sphere n) :
    (univ.pi (fun _ : Fin m => {a : Sphere n | inner ℝ (a : Space n) (y : Space n) ≤ 0}))ᶜ ⊆
      covered (m := m) y ∧
    covered (m := m) y ⊆
      (univ.pi (fun _ : Fin m => {a : Sphere n | inner ℝ (a : Space n) (y : Space n) < 0}))ᶜ := by
  constructor
  · intro a ha
    simp only [mem_compl_iff, mem_univ_pi, mem_setOf_eq, not_forall, not_le] at ha
    obtain ⟨i, hi⟩ := ha
    set c := inner ℝ (a i : Space n) (y : Space n)
    have hp := pi_gt_three
    refine ⟨min c (1 / 2), ⟨lt_min hi (by norm_num), by
      have := min_le_right c (1 / 2); linarith⟩, ?_⟩
    intro z hz
    simp only [cap, mem_setOf_eq] at hz
    refine mem_iUnion.2 ⟨i, ?_⟩
    simp only [cap, mem_setOf_eq, cos_pi_div_two]
    have hcos := one_sub_sq_div_two_le_cos (x := min c (1 / 2))
    have hm1 := min_le_left c (1 / 2)
    have hm0 : 0 < min c (1 / 2) := lt_min hi (by norm_num)
    have hsq : min c (1 / 2) ^ 2 ≤ c ^ 2 := by nlinarith
    have hcs := real_inner_mul_inner_self_le ((z : Space n) - y) (a i : Space n)
    rw [unit_inner (a i)] at hcs
    have hdd : inner ℝ ((z : Space n) - y) ((z : Space n) - y) =
        2 - 2 * inner ℝ (z : Space n) (y : Space n) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, unit_inner z, unit_inner y,
        real_inner_comm (y : Space n) z]; ring
    have hda : inner ℝ ((z : Space n) - y) (a i : Space n) =
        inner ℝ (z : Space n) (a i : Space n) - c := by
      rw [inner_sub_left, real_inner_comm (a i : Space n) y]
    rw [hdd, hda] at hcs
    nlinarith
  · intro a ha hB
    obtain ⟨β, hβ, hsub⟩ := ha
    have hy : y ∈ cap y β := by
      simp only [cap, mem_setOf_eq, unit_inner y]; exact cos_le_one β
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hy)
    simp only [cap, mem_setOf_eq, cos_pi_div_two] at hi
    have := hB i (mem_univ i)
    simp only [mem_setOf_eq] at this
    rw [real_inner_comm] at hi
    linarith

end X267

theorem OMA.solution : type_of% @OMA.S_mo_267347.main := by
  intro n m x y α ha1 ha2 hxy
  have hp := pi_pos
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set e : OMA.S_mo_267347.Space n :=
    (sin α)⁻¹ • ((y : OMA.S_mo_267347.Space n) - cos α • (x : OMA.S_mo_267347.Space n)) with he
  have hx1 := X267.unit_inner x
  have hy1 := X267.unit_inner y
  have hxe : inner ℝ (x : OMA.S_mo_267347.Space n) e = 0 := by
    rw [he, inner_smul_right, inner_sub_right, real_inner_smul_right, hxy, hx1]; ring
  have hee : inner ℝ e e = 1 := by
    rw [he, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (x : OMA.S_mo_267347.Space n) y, hxy, hx1, hy1]
    have h := sin_sq_add_cos_sq α
    simp only [conj_trivial]
    field_simp
    nlinarith
  have hen : ‖e‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hee
    have := norm_nonneg e
    nlinarith
  have hon : Orthonormal ℝ ![(x : OMA.S_mo_267347.Space n), e] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hx1, hen, hxe, real_inner_comm (x : OMA.S_mo_267347.Space n) e]
  have h2 : 2 ≤ n := by
    have := hon.linearIndependent.fintype_card_le_finrank
    simpa using this
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin (k + 2))) (ι := Fin (k + 2)) (by simp)
    (v := fun i => if i = 0 then (x : OMA.S_mo_267347.Space (k + 2)) else if i = 1 then e else 0)
    (s := {i | i.val < 2}) (by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [mem_setOf_eq] at hi hj
      have hi' : i = 0 ∨ i = 1 := by
        rcases i with ⟨_ | _ | i, _⟩
        · left; rfl
        · right; rfl
        · simp at hi
      have hj' : j = 0 ∨ j = 1 := by
        rcases j with ⟨_ | _ | j, _⟩
        · left; rfl
        · right; rfl
        · simp at hj
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
        simp [hx1, hen, hxe, real_inner_comm (x : OMA.S_mo_267347.Space (k + 2)) e])
  have hb0 : b 0 = (x : OMA.S_mo_267347.Space (k + 2)) := by
    simpa using hb 0 (by simp)
  have hb1 : b 1 = e := by
    simpa using hb 1 (by simp)
  have hy : (y : OMA.S_mo_267347.Space (k + 2)) = cos α • b 0 + sin α • b 1 := by
    rw [hb0, hb1, he, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    abel
  obtain ⟨hprob, hle, hlt⟩ := X267.hemi k b x y α ha1 ha2 hb0 hy
  obtain ⟨hs1, hs2⟩ := X267.cov_sub (m := m) y
  set q := ENNReal.ofReal (α / π)
  have hmeasA : MeasurableSet (univ.pi (fun _ : Fin m =>
      {a : OMA.S_mo_267347.Sphere (k + 2) | inner ℝ (a : OMA.S_mo_267347.Space (k + 2))
        (y : OMA.S_mo_267347.Space (k + 2)) ≤ 0})) :=
    MeasurableSet.univ_pi fun _ => measurableSet_le (by fun_prop) measurable_const
  have hmeasB : MeasurableSet (univ.pi (fun _ : Fin m =>
      {a : OMA.S_mo_267347.Sphere (k + 2) | inner ℝ (a : OMA.S_mo_267347.Space (k + 2))
        (y : OMA.S_mo_267347.Space (k + 2)) < 0})) :=
    MeasurableSet.univ_pi fun _ => measurableSet_lt (by fun_prop) measurable_const
  have hA := prob_compl_eq_one_sub (μ := Measure.pi (fun _ : Fin m => OMA.S_mo_267347.hemisLaw x))
    hmeasA
  have hB := prob_compl_eq_one_sub (μ := Measure.pi (fun _ : Fin m => OMA.S_mo_267347.hemisLaw x))
    hmeasB
  rw [Measure.pi_pi] at hA hB
  simp only [hle, hlt, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hA hB
  have hcov : (Measure.pi (fun _ : Fin m => OMA.S_mo_267347.hemisLaw x))
      (OMA.S_mo_267347.covered (m := m) y) = 1 - q ^ m :=
    le_antisymm (hB ▸ measure_mono hs2) (hA ▸ measure_mono hs1)
  have hq : q ≤ 1 := ENNReal.ofReal_le_one.2 ((div_le_one hp).2 (by linarith))
  rw [measureReal_def, hcov, ENNReal.toReal_sub_of_le (pow_le_one₀ (by positivity) hq) ENNReal.one_ne_top,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (div_nonneg (by linarith) hp.le), ENNReal.toReal_one]
