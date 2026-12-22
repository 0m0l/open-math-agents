import OMAStatements.S_mo_180096
import Mathlib

-- Problem: mo-180096
-- Upstream: https://mathoverflow.net/questions/180096
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_180096.main := by
  intro I R _ V _ _ D g
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i s hs => ?_, fun i j h v => ?_⟩
    · rw [h2 _ _ s hs, h1]
    · obtain ⟨e, he, hev⟩ := D.eval i j
      rw [← hev, ← hev, h2 _ _ e he, h3]
  · rintro ⟨h1, h2⟩
    have nat : ∀ i j (f : V i →ₗ[R] V j), D.arrow i j f →
        ∀ v, g j (f v) = f (g i v) := by
      intro i j f hf v
      obtain ⟨s, hs, hsf⟩ := D.sectionOf i j f hf
      have h := h2 i j (s (D.eps 1)) v
      rw [h1 _ s hs, hsf] at h
      exact h.symm
    refine ⟨?_, nat, fun i j v w => ?_⟩
    · obtain ⟨s, hs, hse⟩ := D.identitySection
      have h := h1 _ s hs
      rwa [hse] at h
    · obtain ⟨c, hc, hcv⟩ := D.curry i j
      rw [← hcv, ← hcv, ← nat _ _ c hc, h2]
