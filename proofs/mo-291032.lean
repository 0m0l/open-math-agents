import OMAStatements.S_mo_291032
import Mathlib

open MeasureTheory Filter Topology

open OMA.S_mo_291032 in
theorem OMA.solution : type_of% @OMA.S_mo_291032.main := by
  intro X _ μ H _ _ _ _ _ _ F
  let S : Submodule ℂ (Lp H 2 μ) :=
    { carrier := {f | ∀ᵐ x ∂μ, F.P x (f x) = f x}
      add_mem' := by
        intro f g hf hg
        simp only [Set.mem_setOf_eq] at hf hg ⊢
        filter_upwards [hf, hg, Lp.coeFn_add f g] with x h1 h2 h3
        rw [h3]; simp [h1, h2]
      zero_mem' := by
        simp only [Set.mem_setOf_eq]
        filter_upwards [Lp.coeFn_zero H 2 μ] with x h
        rw [h]; simp
      smul_mem' := by
        intro c f hf
        simp only [Set.mem_setOf_eq] at hf ⊢
        filter_upwards [hf, Lp.coeFn_smul c f] with x h1 h3
        rw [h3]; simp [h1] }
  refine ⟨S, ?_, fun f => Iff.rfl, ?_⟩
  · apply IsSeqClosed.isClosed
    intro u f hu hf
    have hm := tendstoInMeasure_of_tendsto_Lp hf
    obtain ⟨ns, -, hns⟩ := hm.exists_seq_tendsto_ae
    have hall : ∀ᵐ x ∂μ, ∀ n, F.P x (u n x) = u n x := ae_all_iff.2 (fun n => hu n)
    show ∀ᵐ x ∂μ, F.P x (f x) = f x
    filter_upwards [hns, hall] with x h1 h2
    have h3 : Tendsto (fun i => F.P x (u (ns i) x)) atTop (𝓝 (F.P x (f x))) :=
      ((F.P x).continuous.tendsto _).comp h1
    simp only [h2] at h3
    exact tendsto_nhds_unique h3 h1
  · intro f g
    rw [Submodule.coe_inner]
    exact L2.inner_def _ _
