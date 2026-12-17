import OMAStatements.S_mo_495234
import Mathlib

namespace OMA.P_mo_495234

open MeasureTheory Set
open scoped ENNReal

abbrev UC := Metric.sphere (0 : ℂ) 1

def pA : UC := ⟨1, by simp⟩
def pB : UC := ⟨Complex.I, by simp⟩
def pC : UC := ⟨-1, by simp⟩
def pD : UC := ⟨-Complex.I, by simp⟩

lemma neg_mem (z : UC) : -(z : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
  have := z.2
  simp only [mem_sphere_zero_iff_norm] at this ⊢
  rw [norm_neg, this]

noncomputable def rho : UC ≃ₜ UC where
  toFun z := ⟨-(z : ℂ), neg_mem z⟩
  invFun z := ⟨-(z : ℂ), neg_mem z⟩
  left_inv z := by ext; simp
  right_inv z := by ext; simp
  continuous_toFun := (continuous_subtype_val.neg).subtype_mk _
  continuous_invFun := (continuous_subtype_val.neg).subtype_mk _

lemma rho_A : rho pA = pC := by ext; simp [rho, pA, pC]
lemma rho_B : rho pB = pD := by ext; simp [rho, pB, pD]
lemma rho_C : rho pC = pA := by ext; simp [rho, pA, pC]
lemma rho_D : rho pD = pB := by ext; simp [rho, pB, pD]

lemma AB : pA ≠ pB := by
  intro h; have := congrArg (fun z : UC => (z : ℂ).im) h; simp [pA, pB] at this
lemma AC : pA ≠ pC := by
  intro h; have := congrArg (fun z : UC => (z : ℂ).re) h; simp [pA, pC] at this; norm_num at this
lemma AD : pA ≠ pD := by
  intro h; have := congrArg (fun z : UC => (z : ℂ).im) h; simp [pA, pD] at this
lemma BC : pB ≠ pC := by
  intro h; have := congrArg (fun z : UC => (z : ℂ).im) h; simp [pB, pC] at this
lemma BD : pB ≠ pD := by
  intro h; have := congrArg (fun z : UC => (z : ℂ).im) h; simp [pB, pD] at this; norm_num at this
lemma CD : pC ≠ pD := by
  intro h; have := congrArg (fun z : UC => (z : ℂ).im) h; simp [pC, pD] at this

noncomputable def a1 : ℝ≥0∞ := ENNReal.ofReal (1 / 10)
noncomputable def a2 : ℝ≥0∞ := ENNReal.ofReal (2 / 10)
noncomputable def a3 : ℝ≥0∞ := ENNReal.ofReal (3 / 10)
noncomputable def a4 : ℝ≥0∞ := ENNReal.ofReal (4 / 10)

lemma a4_eq : a4 = a2 + a2 := by
  rw [a4, a2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
lemma a3_eq : a3 = a1 + a2 := by
  rw [a3, a1, a2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

noncomputable def mu : Measure UC :=
  a4 • Measure.dirac pA + a3 • Measure.dirac pB + a2 • Measure.dirac pC + a1 • Measure.dirac pD

noncomputable def nu' : Measure UC :=
  a2 • Measure.dirac pA + a1 • Measure.dirac pB + a4 • Measure.dirac pC + a3 • Measure.dirac pD

lemma map_mu : mu.map rho = nu' := by
  have hm : Measurable rho := rho.continuous.measurable
  simp only [mu, nu', Measure.map_add _ _ hm, Measure.map_smul, Measure.map_dirac' hm, rho_A,
    rho_B, rho_C, rho_D]
  abel

lemma four_zero {a b c d : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (s : Set UC) (hs : MeasurableSet s) :
    (a • Measure.dirac pA + b • Measure.dirac pB + c • Measure.dirac pC +
      d • Measure.dirac pD) s = 0 ↔ pA ∉ s ∧ pB ∉ s ∧ pC ∉ s ∧ pD ∉ s := by
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul,
    add_eq_zero, mul_eq_zero, ha, hb, hc, hd, false_or, indicator_apply_eq_zero,
    Pi.one_apply, one_ne_zero, imp_false, and_assoc]

lemma pos1 : a1 ≠ 0 := by simp [a1]
lemma pos2 : a2 ≠ 0 := by simp [a2]
lemma pos3 : a3 ≠ 0 := by simp [a3]
lemma pos4 : a4 ≠ 0 := by simp [a4]

lemma nu_single (y : UC) (hy : y ≠ pC) : nu' {y} ≠ a4 := by
  simp only [nu', Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _
    (measurableSet_singleton y), smul_eq_mul, indicator_apply, mem_singleton_iff, Pi.one_apply]
  have h1 : a1 ≠ a4 := by
    rw [a1, a4]; intro h; rw [ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at h
    norm_num at h
  have h2 : a2 ≠ a4 := by
    rw [a2, a4]; intro h; rw [ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at h
    norm_num at h
  have h3 : a3 ≠ a4 := by
    rw [a3, a4]; intro h; rw [ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at h
    norm_num at h
  have hC : ¬ pC = y := fun h => hy h.symm
  by_cases hA : pA = y
  · subst hA
    simp [AB.symm, AD.symm, hC, h2]
  · by_cases hB : pB = y
    · subst hB
      simp [hA, BD.symm, hC, h1]
    · by_cases hD : pD = y
      · subst hD
        simp [hA, hB, hC, h3]
      · simp [hA, hB, hC, hD, pos4.symm]

lemma norm_one_add_I : ‖(1 : ℂ) + Complex.I‖ ≤ 3 / 2 := by
  have h : (1 : ℂ) + Complex.I = ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I := by simp
  rw [h, Complex.norm_add_mul_I]
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

end OMA.P_mo_495234

open MeasureTheory Set OMA.P_mo_495234 in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_495234.main := by
  constructor
  · intro X _ _ _ γ μ ν _ _ _
    unfold OMA.S_mo_495234.wassersteinInfinity OMA.S_mo_495234.homeomorphismDistance
    letI : MeasurableSpace (X × X) := borel (X × X)
    haveI : BorelSpace (X × X) := ⟨rfl⟩
    refine le_iInf₂ fun h hh => ?_
    have hgm : Measurable (fun x : X => (x, h x)) :=
      (continuous_id.prodMk h.continuous).measurable
    refine iInf₂_le_of_le (μ.map fun x => (x, h x)) ⟨?_, ?_⟩ ?_
    · rw [Measure.map_map continuous_fst.measurable hgm]
      exact Measure.map_id
    · rw [Measure.map_map continuous_snd.measurable hgm]
      exact hh.2
    · refine essSup_le_of_ae_le _ ?_
      have hset : MeasurableSet {p : X × X | edist p.1 p.2 ≤ ⨆ x, edist (h x) x} :=
        measurableSet_le continuous_edist.measurable measurable_const
      rw [Filter.EventuallyLE, ae_map_iff hgm.aemeasurable hset]
      exact Filter.Eventually.of_forall fun x => by
        show edist x (h x) ≤ ⨆ x, edist (h x) x
        rw [edist_comm]
        exact le_iSup (fun x => edist (h x) x) x
  · haveI : IsProbabilityMeasure mu := by
      constructor
      simp only [mu, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one,
        a1, a2, a3, a4]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    refine ⟨mu, mu, mu.map rho, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨Homeomorph.refl _, ⟨∅, isCompact_empty, fun x _ => rfl⟩, Measure.map_id⟩
    · exact ⟨rho, ⟨univ, isCompact_univ, fun x hx => absurd (mem_univ x) hx⟩, rfl⟩
    · rw [map_mu]
      refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
      rw [nu', four_zero pos2 pos1 pos4 pos3 s hs] at h0
      rw [mu, four_zero pos4 pos3 pos2 pos1 s hs]
      exact h0
    · rw [map_mu]
      refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
      rw [mu, four_zero pos4 pos3 pos2 pos1 s hs] at h0
      rw [nu', four_zero pos2 pos1 pos4 pos3 s hs]
      exact h0
    · -- the inequality
      have hW : OMA.S_mo_495234.wassersteinInfinity mu (mu.map rho) ≤ ENNReal.ofReal (3 / 2) := by
        unfold OMA.S_mo_495234.wassersteinInfinity
        letI : MeasurableSpace (UC × UC) := borel (UC × UC)
        haveI : BorelSpace (UC × UC) := ⟨rfl⟩
        let π : Measure (UC × UC) :=
          a2 • Measure.dirac (pA, pA) + a2 • Measure.dirac (pA, pD) +
          a1 • Measure.dirac (pB, pB) + a2 • Measure.dirac (pB, pC) +
          a2 • Measure.dirac (pC, pC) + a1 • Measure.dirac (pD, pD)
        refine iInf₂_le_of_le π ⟨?_, ?_⟩ ?_
        · have hm : Measurable (Prod.fst : UC × UC → UC) := continuous_fst.measurable
          simp only [π, Measure.map_add _ _ hm, Measure.map_smul, Measure.map_dirac' hm]
          rw [mu, a4_eq, a3_eq, add_smul, add_smul]
          abel
        · have hm : Measurable (Prod.snd : UC × UC → UC) := continuous_snd.measurable
          simp only [π, Measure.map_add _ _ hm, Measure.map_smul, Measure.map_dirac' hm]
          rw [map_mu, nu', a4_eq, a3_eq, add_smul, add_smul]
          abel
        · refine essSup_le_of_ae_le _ ?_
          have hset : MeasurableSet {p : UC × UC | edist p.1 p.2 ≤ ENNReal.ofReal (3 / 2)} :=
            measurableSet_le continuous_edist.measurable measurable_const
          have hpt : ∀ q ∈ ({(pA, pA), (pA, pD), (pB, pB), (pB, pC), (pC, pC), (pD, pD)} :
              Set (UC × UC)), edist q.1 q.2 ≤ ENNReal.ofReal (3 / 2) := by
            intro q hq
            simp only [mem_insert_iff, mem_singleton_iff] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
            all_goals
              first
                | (simp only [edist_self]; exact zero_le _)
                | (rw [edist_dist, Subtype.dist_eq]
                   apply ENNReal.ofReal_le_ofReal
                   simp only [pA, pB, pC, pD, dist_eq_norm]
                   first
                     | (norm_num; done)
                     | (rw [show (1 : ℂ) - -Complex.I = 1 + Complex.I by ring]
                        exact norm_one_add_I)
                     | (rw [show Complex.I - -1 = 1 + Complex.I by ring]
                        exact norm_one_add_I))
          simp only [Filter.EventuallyLE, π, ae_add_measure_iff]
          refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
            refine Measure.ae_smul_measure ((ae_dirac_iff hset).2 (hpt _ (by simp))) _
      have hH : (2 : ℝ≥0∞) ≤ OMA.S_mo_495234.homeomorphismDistance mu (mu.map rho) := by
        unfold OMA.S_mo_495234.homeomorphismDistance
        refine le_iInf₂ fun h hh => ?_
        have hmeas : Measurable h := h.continuous.measurable
        have hsing : (mu.map rho) {h pA} = a4 := by
          rw [← hh.2, Measure.map_apply hmeas (measurableSet_singleton _)]
          have : h ⁻¹' {h pA} = {pA} := by
            ext z; simp [h.injective.eq_iff]
          rw [this, mu]
          simp [Measure.add_apply, Measure.smul_apply, AB, AC, AD]
        rw [map_mu] at hsing
        have hC : h pA = pC := by
          by_contra hne
          exact nu_single _ hne hsing
        refine le_iSup_of_le pA ?_
        rw [hC, edist_dist, Subtype.dist_eq]
        simp only [pA, pC, dist_eq_norm]
        rw [show (-1 : ℂ) - 1 = -2 by ring, norm_neg]
        simp
      calc OMA.S_mo_495234.wassersteinInfinity mu (mu.map rho) ≤ ENNReal.ofReal (3 / 2) := hW
        _ < 2 := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
          exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
        _ ≤ _ := hH
