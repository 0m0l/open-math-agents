import OMAStatements.S_mo_402775
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402775.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G M _ _ S
    have hpres : OMA.S_mo_402775.preserves S (OMA.S_mo_402775.setStabilizer S : Subgroup G) := by
      intro g hg x hx
      exact (hg x).mpr hx
    have hmax : ∀ H : Subgroup G, OMA.S_mo_402775.preserves S H →
        H ≤ OMA.S_mo_402775.setStabilizer S := by
      intro H hH g hg x
      constructor
      · intro hgx
        have := hH g⁻¹ (H.inv_mem hg) (g • x) hgx
        simpa using this
      · intro hx
        exact hH g hg x hx
    refine ⟨hpres, hmax, ?_⟩
    constructor
    · rintro ⟨H, hH, hc⟩ x hx y hy
      obtain ⟨g, hg, e⟩ := hc x hx y hy
      exact ⟨g, hmax H hH hg, e⟩
    · intro hc
      exact ⟨_, hpres, hc⟩
  · intro G M N _ _ _ h f hf b
    refine ⟨MulAction.stabilizer G b, ?_, ?_⟩
    · intro g hg x hx
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
      rw [hf, hx]
      exact hg
    · intro x hx y hy
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
      obtain ⟨g, hg⟩ := h x y
      refine ⟨g, ?_, hg⟩
      show g • b = b
      rw [← hx, ← hf, hg, hy, hx]
  · rintro ⟨H, hp, hc⟩
    obtain ⟨g, hg, e⟩ := hc (1/4) ⟨by norm_num, by norm_num⟩ (1/2) ⟨by norm_num, by norm_num⟩
    have := hp g hg (7/8) ⟨by norm_num, by norm_num⟩
    have hg' : g = 1/4 := by linarith
    rw [hg'] at this
    norm_num at this
