import OMAStatements.S_mo_366789
import Mathlib

open Topology Filter OMA.S_mo_366789

theorem OMA.solution : type_of% @OMA.S_mo_366789.main := by
  intro h
  let J : Jet := ⟨(0, 0), ⟨0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩
  have hv : J ∈ {j | InV j} := ⟨rfl, rfl⟩
  rw [show {j | InV j} = {j | InS j} from h] at hv
  obtain ⟨_, U, W, _, _, he, hu, hw⟩ := hv
  have hg : Dt U =ᶠ[𝓝 J.base] W := he.mono fun _ e => e.1
  have hd : Dt (Dt U) J.base = Dt W J.base := by
    unfold Dt at *
    rw [hg.fderiv_eq]
  have h1 : Dt (Dt U) J.base = 1 := congrArg Coords.tt hu
  have h0 : Dt W J.base = 0 := congrArg Coords.t hw
  linarith
