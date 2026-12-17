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
    subst hy1
    exact hy2
  · intro Δ hcyl hsec hunif A hA hne
    obtain ⟨a, ha⟩ := hne
    obtain ⟨S, hSΔ, hSR, hS⟩ := hunif _ (hcyl A hA)
    obtain ⟨b, hb, huniq⟩ := hS a ⟨a, ha⟩
    have hsecS := hsec S hSΔ a
    have heq : (fun y : X => (a, y)) ⁻¹' S = {b} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hy
        exact huniq y hy
      · intro hy
        subst hy
        exact hb
    rw [heq] at hsecS
    have hbA : b ∈ A := hSR hb
    exact ⟨b, hbA, hsecS⟩
