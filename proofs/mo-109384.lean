import OMAStatements.S_mo_109384
import Mathlib

namespace T109384
open MeasureTheory ProbabilityTheory OMA.S_mo_109384

noncomputable def μ0 : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

noncomputable def Y : Bool → ℝ := fun b => if b then 1/2 else 0

noncomputable def X0 : ℕ → Bool → ℝ := fun i ω => if i = 0 then -3 else Y ω

def lab0 : ℕ → Bool → Bool := fun i _ => decide (i = 0)

lemma μtrue : μ0 {true} = 1/2 := by
  simp [μ0]

lemma hXm : ∀ i, Measurable (X0 i) := fun _ => measurable_of_countable _

lemma lawB_ne : Measure.dirac (-3 : ℝ) ≠ μ0.map Y := by
  intro h
  have h1 := congrArg (fun m : Measure ℝ => m {-3}) h
  rw [Measure.dirac_apply_of_mem (Set.mem_singleton _), Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _)] at h1
  have : Y ⁻¹' {-3} = ∅ := by
    ext b; cases b <;> norm_num [Y]
  rw [this] at h1
  simp at h1

end T109384

open MeasureTheory ProbabilityTheory OMA.S_mo_109384 T109384 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109384.main) := by
  intro H
  have : IsProbabilityMeasure μ0 := by unfold μ0; infer_instance
  have : IsProbabilityMeasure (μ0.map Y) :=
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have hT : IsStoppingTime (past X0 hXm) (fun _ => ((0 : ℕ) : WithTop ℕ)) :=
    isStoppingTime_const _ _
  have key := H (Ω := Bool) μ0 X0 lab0 (fun _ => 0) (Measure.dirac (-3)) (μ0.map Y) 3 hXm
    (fun _ => measurable_of_countable _) ?_ ?_ ?_ hT ?_ ?_ lawB_ne ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [stoppedSum] at key
  · intro i ω; unfold X0 Y; split_ifs <;> norm_num
  · intro hI
    have h12 := hI.indepFun (show (1:ℕ) ≠ 2 by decide)
    have := h12.measure_inter_preimage_eq_mul {1/2} {1/2} (measurableSet_singleton _)
      (measurableSet_singleton _)
    have e : X0 1 ⁻¹' {1/2} = {true} := by
      ext b; cases b <;> norm_num [X0, Y]
    have e2 : X0 2 ⁻¹' {1/2} = {true} := by
      ext b; cases b <;> norm_num [X0, Y]
    rw [e, e2, Set.inter_self, μtrue] at this
    have h2 := congrArg ENNReal.toReal this
    simp [ENNReal.toReal_mul, ENNReal.toReal_inv] at h2
  · refine ⟨0, 1, ?_⟩
    have e1 : X0 1 = Y := by funext b; simp [X0]
    have e0 : X0 0 = fun _ => -3 := by funext b; simp [X0]
    rw [e1, e0, Measure.map_const, measure_univ, one_smul]
    exact lawB_ne
  · simp
  · intro j s hs
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · show μ0 ({ω : Bool | 0 ≤ 0} ∩ _) = μ0 {ω : Bool | 0 ≤ 0} * _
      simp only [le_refl, Set.ofPred_true, Set.univ_inter, measure_univ, one_mul]
    · have : {ω : Bool | j ≤ (0:ℕ)} = ∅ := by ext; simp; omega
      show μ0 ({ω : Bool | j ≤ 0} ∩ _) = μ0 {ω : Bool | j ≤ 0} * _
      rw [this]; simp
  · intro i s hs
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have hu : {ω : Bool | lab0 0 ω = true} = Set.univ := Set.eq_univ_of_forall (fun _ => by simp [lab0])
      rw [hu, measure_univ, one_mul, Measure.dirac_apply' _ hs]
      by_cases h : (-3 : ℝ) ∈ s
      · have : {ω : Bool | lab0 0 ω = true ∧ X0 0 ω ∈ s} = Set.univ :=
          Set.eq_univ_of_forall (fun _ => by simp [lab0, X0, h])
        rw [this, measure_univ, Set.indicator_of_mem h]; rfl
      · have : {ω : Bool | lab0 0 ω = true ∧ X0 0 ω ∈ s} = ∅ := by
          ext; simp [lab0, X0, h]
        rw [this, measure_empty, Set.indicator_of_notMem h]
    · have e : {ω : Bool | lab0 i ω = true} = ∅ := by ext; simp [lab0]; omega
      have e2 : {ω : Bool | lab0 i ω = true ∧ X0 i ω ∈ s} = ∅ := by ext; simp [lab0]; omega
      rw [e, e2]; simp
  · intro i s hs
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have e : {ω : Bool | lab0 0 ω = false} = ∅ := by ext; simp [lab0]
      have e2 : {ω : Bool | lab0 0 ω = false ∧ X0 0 ω ∈ s} = ∅ := by ext; simp [lab0]
      rw [e, e2]; simp
    · have hu : {ω : Bool | lab0 i ω = false} = Set.univ :=
        Set.eq_univ_of_forall (fun _ => by simp [lab0]; omega)
      have e2 : {ω : Bool | lab0 i ω = false ∧ X0 i ω ∈ s} = Y ⁻¹' s := by
        ext ω; simp [lab0, X0, Nat.pos_iff_ne_zero.mp hi]
      rw [hu, e2, measure_univ, one_mul, Measure.map_apply (measurable_of_countable _) hs]
  · exact integrable_dirac (by simp)
  · rw [integrable_map_measure (measurable_id'.aestronglyMeasurable) (measurable_of_countable _).aemeasurable]
    exact Integrable.of_finite
  · rw [integral_dirac]; norm_num
  · rw [integral_map (measurable_of_countable _).aemeasurable measurable_id'.aestronglyMeasurable]
    have hb : ∀ b, Y b ≤ 1/2 := by intro b; cases b <;> norm_num [Y]
    calc ∫ b, Y b ∂μ0 ≤ ∫ _b, (1/2 : ℝ) ∂μ0 := integral_mono Integrable.of_finite (integrable_const _) hb
      _ < 1 := by rw [integral_const, probReal_univ]; norm_num
  · simp [labeledCount]
