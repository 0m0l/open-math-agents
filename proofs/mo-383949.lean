import OMAStatements.S_mo_383949
import Mathlib

-- Problem: mo-383949
-- Upstream: https://mathoverflow.net/questions/383949
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_383949.main := by
  have product : ∀ (R : Type) [CommRing R] (H : OMA.S_mo_383949.CohomGrading R)
      (S₁ S₂ S : Type) [CommRing S₁] [CommRing S₂] [CommRing S]
      (G₁ : OMA.S_mo_383949.GysinData H S₁) (G₂ : OMA.S_mo_383949.GysinData H S₂)
      (G : OMA.S_mo_383949.GysinData H S),
      OMA.S_mo_383949.GysinSumCover G₁ G₂ G →
      ∃ c : R, H.deg c 0 ∧ G₁.euler * G₂.euler = c * G.euler := by
    intro R _ H S₁ S₂ S _ _ _ G₁ G₂ G cover
    apply G.gysin_exact
    · rw [cover.rank_eq, Nat.mul_add]
      exact H.deg_mul G₁.euler_deg G₂.euler_deg
    · rw [map_mul]
      exact cover.cup_vanish _ _ ((cover.res₁_comp _).trans G₁.pull_euler)
        ((cover.res₂_comp _).trans G₂.pull_euler)
  refine ⟨product, ?_, ?_⟩
  · intro R _ H S _ G sec h
    rw [← h G.euler, G.pull_euler, map_zero]
  · intro R _ H S₁ S₂ S _ _ _ G₁ G₂ G cover integers T _ f test free X _ g
    obtain ⟨c, hc, eq⟩ := product R H S₁ S₂ S G₁ G₂ G cover
    obtain ⟨k, rfl⟩ := integers c hc
    have mapped := congrArg f eq
    rw [map_mul, map_mul, map_intCast, ← test] at mapped
    have hk : k - 1 = 0 := by
      apply free
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← mapped, sub_self]
    rw [sub_eq_zero.mp hk, Int.cast_one, one_mul] at eq
    rw [← map_mul, eq]
