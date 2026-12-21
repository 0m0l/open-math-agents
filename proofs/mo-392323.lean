import OMAStatements.S_mo_392323
import Mathlib

open OMA.S_mo_392323 in
theorem OMA.solution : type_of% @OMA.S_mo_392323.main := by
  refine ⟨fun W Γ Δ A B => ⟨?_, ?_⟩, ?_⟩
  · intro w hw
    refine ⟨_, rfl, fun hΓ => ?_⟩
    obtain ⟨Q, hQ, hQw⟩ := hw _ rfl hΓ
    rcases hQ with rfl | hQ
    · exact ⟨_, Or.inl rfl, Or.inl hQw⟩
    · exact ⟨Q, Or.inr hQ, hQw⟩
  · intro h w hΓ
    obtain ⟨Q, hQ, hQw⟩ := h w hΓ
    rcases hQ with rfl | hQ
    · exact ⟨_, Or.inl rfl, Or.inl hQw⟩
    · exact ⟨Q, Or.inr hQ, hQw⟩
  · refine ⟨Bool, ∅, {fun w => w = true}, ∅, ∅, fun h => ?_, fun h => ?_⟩
    · exfalso
      obtain ⟨Q, hQ, hQw⟩ := h false (by simp)
      rw [Set.mem_singleton_iff] at hQ
      subst hQ
      simp at hQw
    · obtain ⟨Q, hQ, hQw⟩ := h true (by
        intro P hP
        rw [Set.mem_singleton_iff] at hP
        subst hP
        intro _
        exact ⟨_, rfl, rfl⟩)
      rw [Set.mem_singleton_iff] at hQ
      subst hQ
      obtain ⟨R, hR, -⟩ := hQw (by simp)
      simp at hR
