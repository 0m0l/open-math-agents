import OMAStatements.S_mo_324179
import Mathlib
open OMA.S_mo_324179 in
theorem OMA.solution : type_of% @OMA.S_mo_324179.main := by
  intro X Y _ _ _ _ f hf ⟨s, hs, hsf⟩ d hX ι _ U hU hcov
  obtain ⟨k, V, hVo, hVcov, hVref, hVmul⟩ :=
    hX (fun i => f ⁻¹' U i) (fun i => (hU i).preimage hf) (fun x => hcov (f x))
  refine ⟨k, fun j => s ⁻¹' V j, fun j => (hVo j).preimage hs, fun y => hVcov (s y),
    fun j => ?_, fun y => ?_⟩
  · obtain ⟨i, hi⟩ := hVref j
    refine ⟨i, fun y hy => ?_⟩
    have h := hi hy
    simp only [Set.mem_preimage] at h
    rwa [hsf y] at h
  · exact hVmul (s y)
