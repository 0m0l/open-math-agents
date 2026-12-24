import OMAStatements.S_mo_344840
import Mathlib

open Filter Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_344840.main := by
  intro D _ samples f interp hmono hdense hf heq hint K hK
  have hpt : ∀ x, Tendsto (fun n => interp n x) atTop (𝓝 (f x)) := by
    have hcl := heq.isClosed_setOfPred_tendsto (l := atTop) hf
    have hsub : (⋃ n, (samples n : Set D)) ⊆
        {x | Tendsto (fun n => interp n x) atTop (𝓝 (f x))} := by
      intro x hx
      obtain ⟨N, hN⟩ := mem_iUnion.1 hx
      have hN' : x ∈ samples N := Finset.mem_coe.1 hN
      exact (tendsto_const_nhds (x := f x)).congr'
        (eventually_atTop.2 ⟨N, fun n hn => (hint n x (hmono hn hN')).symm⟩)
    have huniv : (univ : Set D) ⊆ {x | Tendsto (fun n => interp n x) atTop (𝓝 (f x))} := by
      rw [← hdense.closure_eq]
      exact closure_minimal hsub hcl
    intro x
    exact huniv (mem_univ x)
  have hK' : ∀ K' ∈ ({K} : Set (Set D)), IsCompact K' := by
    intro K' hK''
    rw [mem_singleton_iff.1 hK'']
    exact hK
  have hE : ∀ K' ∈ ({K} : Set (Set D)), EquicontinuousOn interp K' :=
    fun K' _ => heq.equicontinuousOn K'
  have key := (EquicontinuousOn.tendsto_uniformOnFun_iff_pi' hK' hE atTop f).2 (by
    rw [tendsto_pi_nhds]
    intro x
    exact hpt x)
  exact (UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 key) K (mem_singleton K)
