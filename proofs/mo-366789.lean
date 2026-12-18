import OMAStatements.S_mo_366789
import Mathlib

open OMA.S_mo_366789 Topology Filter in
theorem OMA.solution : type_of% @OMA.S_mo_366789.main := by
  intro h
  let J : Jet := ⟨(0, 0), ⟨0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩
  have hV : InV J := ⟨rfl, rfl⟩
  have hS : J ∈ {J | InS J} := by
    unfold LocallySolvable at h
    rw [← h]; exact hV
  obtain ⟨-, U, W, -, -, hev, hU, hW⟩ := hS
  have hev' : (Dt U) =ᶠ[𝓝 J.base] W := hev.mono (fun p hp => hp.1)
  have h1 : Dt (Dt U) J.base = Dt W J.base := by
    show fderiv ℝ (Dt U) J.base (1, 0) = fderiv ℝ W J.base (1, 0)
    rw [hev'.fderiv_eq]
  have a := congrArg Coords.tt hU
  have b := congrArg Coords.t hW
  have a' : Dt (Dt U) J.base = 1 := a
  have b' : Dt W J.base = 0 := b
  rw [h1, b'] at a'
  norm_num at a'
