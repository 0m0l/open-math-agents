import OMAStatements.S_mo_58245
import Mathlib

namespace OMA.S_mo_58245.Proof

open MeasureTheory ProbabilityTheory Filter Topology unitInterval OMA.S_mo_58245

/-- The coarsest topology making every event reading continuous. -/
noncomputable def tau (X : Type) [MeasurableSpace X] : TopologicalSpace (ProbabilityMeasure X) :=
  ⨅ s : Set X, TopologicalSpace.induced (fun μ => eventReading μ s) inferInstance

noncomputable def r (p : unitInterval) (s : Set Bool) : ℝ := by
  classical
  exact (if true ∈ s then (p : ℝ) else 0) + (if false ∈ s then 1 - (p : ℝ) else 0)

theorem real_eq (p : unitInterval) (s : Set Bool) :
    ((binaryMeasure p : ProbabilityMeasure Bool) : Measure Bool).real s = r p s := by
  classical
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  change (bernoulliMeasure true false p).real s = r p s
  rw [bernoulliMeasure_real_apply p hs]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [r, ht, hf]

theorem reading_eq (p : unitInterval) (s : Set Bool) :
    eventReading (binaryMeasure p) s = (r p s, decide (r p s = 0)) := by
  classical
  unfold eventReading
  rw [real_eq]

theorem r_continuous (s : Set Bool) : Continuous fun p : unitInterval => r p s := by
  classical
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp only [r, ht, hf, if_true, if_false] <;>
    fun_prop

theorem r_zero_iff (p : unitInterval) (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) (s : Set Bool) :
    r p s = 0 ↔ (true ∉ s ∧ false ∉ s) := by
  classical
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
    simp only [r, ht, hf, if_true, if_false, not_true_eq_false, not_false_eq_true, false_and,
      and_false, and_true, true_and, iff_false, iff_true] <;>
    first | (intro h; linarith) | norm_num

end OMA.S_mo_58245.Proof

open MeasureTheory ProbabilityTheory Filter Topology unitInterval OMA.S_mo_58245
  OMA.S_mo_58245.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_58245.main := by
  refine ⟨fun X _ => tau X, ?_, ?_, ?_⟩
  · intro X _ s _
    show @Continuous _ _ (tau X) _ _
    unfold tau
    exact continuous_iInf_dom (i := s) continuous_induced_dom
  · intro a ha0 ha1
    unfold ContinuousAt
    change Tendsto binaryMeasure (𝓝 a) (@nhds _ (⨅ s : Set Bool,
      TopologicalSpace.induced (fun μ => eventReading μ s) inferInstance) (binaryMeasure a))
    rw [nhds_iInf]
    refine tendsto_iInf.2 fun s => ?_
    rw [nhds_induced (fun μ : ProbabilityMeasure Bool => eventReading μ s), tendsto_comap_iff]
    have hfun : (fun μ => eventReading μ s) ∘ binaryMeasure =
        fun p => (r p s, decide (r p s = 0)) := by
      funext p; exact reading_eq p s
    rw [hfun, reading_eq a s]
    refine Tendsto.prodMk_nhds ((r_continuous s).tendsto a) ?_
    have hopen : IsOpen {p : unitInterval | 0 < (p : ℝ) ∧ (p : ℝ) < 1} :=
      (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
    have hev : ∀ᶠ p in 𝓝 a, decide (r a s = 0) = decide (r p s = 0) := by
      filter_upwards [hopen.mem_nhds ⟨ha0, ha1⟩] with p hp
      exact decide_eq_decide.mpr ((r_zero_iff a ha0 ha1 s).trans (r_zero_iff p hp.1 hp.2 s).symm)
    exact tendsto_const_nhds.congr' hev
  · intro p _ hpos htend
    change Tendsto _ atTop (@nhds _ (⨅ s : Set Bool,
      TopologicalSpace.induced (fun μ => eventReading μ s) inferInstance) (binaryMeasure 0)) at htend
    rw [nhds_iInf] at htend
    have h1 := tendsto_iInf.1 htend {true}
    rw [nhds_induced, tendsto_comap_iff] at h1
    have h2 := (continuous_snd.tendsto _).comp h1
    have hv : ∀ n, ((fun x : ℝ × Bool => x.2) ∘ (fun μ => eventReading μ {true}) ∘
        fun n => binaryMeasure (p n)) n = false := by
      intro n
      simp only [Function.comp_apply]
      rw [reading_eq]
      simp only [decide_eq_false_iff_not, r, Set.mem_singleton_iff, if_true]
      simp
      exact fun h => (hpos n).ne' (by simp [h])
    have h0 : (eventReading (binaryMeasure 0) {true}).2 = true := by
      rw [reading_eq]
      simp [r]
    rw [show ((fun x : ℝ × Bool => x.2) ∘ (fun μ => eventReading μ {true}) ∘
        fun n => binaryMeasure (p n)) = fun _ => false from funext hv, h0] at h2
    exact absurd (tendsto_const_nhds_iff.mp h2) (by decide)
