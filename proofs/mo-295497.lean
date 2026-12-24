import OMAStatements.S_mo_295497
import Mathlib

open Filter Set Metric
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_295497.main := by
  intro X _ A hA f hf
  classical
  refine ⟨fun x => if hx : x ∈ A then f ⟨x,hx⟩ else (infDist x A)⁻¹, fun x r hr => ?_, fun a => by simp [a.2]⟩
  dsimp only at hr ⊢
  split at hr <;> rename_i hx
  · have hw := (eventually_nhds_subtype_iff A ⟨x,hx⟩ (fun y : X => ∀ hy : y ∈ A, r < f ⟨y,hy⟩)).mp
      ((hf ⟨x,hx⟩ r hr).mono fun y h _ => h)
    -- A positive distance tending to zero gives every lower bound at once.
    have hd := (continuous_infDist_pt A).tendsto x
    rw [infDist_zero_of_mem hx] at hd
    filter_upwards [eventually_nhdsWithin_iff.mp hw,
      hd.eventually (eventually_nhdsWithin_iff.mp
        (tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop r)))] with y hy hi
    split <;> rename_i h
    · exact hy h h
    · exact hi ((hA.notMem_iff_infDist_pos ⟨x,hx⟩).mp h)
  · filter_upwards [hA.isOpen_compl.mem_nhds hx,
      (continuousAt_inv_infDist_pt (by rwa [hA.closure_eq])).eventually
        (eventually_gt_nhds hr)] with y hy hi
    rw [dif_neg (show y ∉ A from hy)]
    exact hi
