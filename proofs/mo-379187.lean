import OMAStatements.S_mo_379187
import Mathlib
open OMA.S_mo_379187 Set MeasureTheory Filter
open scoped Topology
theorem OMA.solution : type_of% @OMA.S_mo_379187.main := by
  constructor
  · have h : datum = (Ici (1:ℝ)).indicator (fun _ => ((1:ℝ),(0:ℝ))) := by
      funext t
      by_cases ht : t < 1 <;> simp [datum, Set.indicator, ht, not_le.mpr, *]
    rw [h]
    exact (memLp_const _).indicator measurableSet_Ici
  · rintro ⟨u, hu, _, he⟩
    let f : ℝ → ℝ := fun t => (u t).1
    have hf : ContinuousOn f (Ioo 0 2) := continuous_fst.comp_continuousOn hu
    have part (s : Set ℝ) (hs : IsOpen s) (hsub : s ⊆ Ioo 0 2) (a : ℝ)
        (ha : ∀ t ∈ s, (datum t).1 = a) : EqOn f (fun _ => a) s := by
      apply Measure.eqOn_of_ae_eq (μ := volume) _ (hf.mono hsub) continuousOn_const (by rw [hs.interior_eq]; exact subset_closure)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub he, ae_restrict_mem hs.measurableSet] with t ht hts
      simpa [f, spatial] using (congrArg Prod.fst ht).trans (ha t hts)
    have hl := part (Ioo 0 1) isOpen_Ioo (Ioo_subset_Ioo le_rfl (by norm_num)) 0 (fun t ht => by simp [datum, ht.2])
    have hr := part (Ioo 1 2) isOpen_Ioo (Ioo_subset_Ioo (by norm_num) le_rfl) 1 (fun t ht => by simp [datum, not_lt.mpr ht.1.le])
    have close (a b c : ℝ) (hab : a < b) (heq : EqOn f (fun _ => c) (Ioo a b)) (hx : (1:ℝ) ∈ Icc a b) : f 1 = c := by
      have hm : (1:ℝ) ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
      haveI := mem_closure_iff_nhdsWithin_neBot.mp hm
      have hc : ContinuousAt f 1 := hf.continuousAt (isOpen_Ioo.mem_nhds (by constructor <;> norm_num))
      apply tendsto_nhds_unique (hc.continuousWithinAt (s := Ioo a b))
      exact tendsto_const_nhds.congr' (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, self_mem_nhdsWithin, fun x hx' => (heq hx').symm⟩)
    have h0 := close 0 1 0 (by norm_num) hl (by constructor <;> norm_num)
    have h1 := close 1 2 1 (by norm_num) hr (by constructor <;> norm_num)
    linarith
