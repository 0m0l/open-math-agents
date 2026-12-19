import OMAStatements.S_mo_344674
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_344674.main := by
  intro X r
  constructor
  · rintro ⟨hrefl, htrans⟩ x y
    exact ⟨fun hxy a hax => htrans hax hxy, fun h => h x (hrefl x)⟩
  · intro h
    refine ⟨fun x => (h x x).mpr fun _ hax => hax, fun a x y hax hxy => (h x y).mp hxy a hax⟩
