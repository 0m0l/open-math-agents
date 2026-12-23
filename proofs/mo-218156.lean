import OMAStatements.S_mo_218156
import Mathlib

-- Problem: mo-218156
-- Upstream: https://mathoverflow.net/questions/218156
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_218156.main := by
  intro ⟨W, _, hW⟩
  exfalso
  have hc : OMA.S_mo_218156.NPComplete OMA.S_mo_218156.cnfSAT :=
    ⟨⟨id, ⟨Turing.idComputableInPolyTime _⟩, fun x => Iff.rfl⟩, fun B hB => hB⟩
  obtain ⟨f, ⟨_, _, himg⟩, _, hlen⟩ := hW _ hc
  have h0 : ([] : List Bool) ∈ OMA.S_mo_218156.cnfSAT :=
    ⟨[], rfl, fun _ => true, by simp⟩
  rw [← himg] at h0
  obtain ⟨w, hw, hfw⟩ := h0
  have := hlen w hw
  rw [hfw] at this
  simp at this
