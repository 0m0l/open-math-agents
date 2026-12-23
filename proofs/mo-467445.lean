import OMAStatements.S_mo_467445
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_467445.main := by
  intro X Γ
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h A hA hne
      obtain ⟨x, hxA, hx⟩ := h A hA hne
      exact ⟨x, hxA, hx⟩
    · intro h A hA hne
      obtain ⟨x, hxA, hx⟩ := h A hA hne
      exact ⟨x, hxA, hx⟩
  · intro D hD x hx
    obtain ⟨y, hy1, hy2⟩ := hD {x} hx (Set.singleton_nonempty x)
    rw [Set.mem_singleton_iff] at hy1
    rw [← hy1]; exact hy2
  · intro Δ h1 h2 h3 A hA hne
    obtain ⟨a, ha⟩ := hne
    obtain ⟨S, hS, hSR, huniq⟩ := h3 _ (h1 A hA)
    obtain ⟨b, hb, hbu⟩ := huniq a ⟨a, ha⟩
    have hslice := h2 S hS a
    have heq : (fun b : X => (a, b)) ⁻¹' S = {b} := by
      ext c
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hc => hbu c hc, fun hc => hc ▸ hb⟩
    rw [heq] at hslice
    exact ⟨b, ⟨hSR hb, hslice⟩⟩
