import OMAStatements.S_mo_75325
import Mathlib

-- Problem: mo-75325
-- Upstream: https://mathoverflow.net/questions/75325
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_75325

theorem OMA.solution : type_of% @OMA.S_mo_75325.main := by
  classical
  intro G Q _ _ π surj L hz hi hm
  have lifts (a : Q) : ∃ x : G, π x = a ∧ ∀ y, π y = a → L x ≤ L y := by
    have h : ∃ n : ℕ, ∃ x : G, π x = a ∧ L x = n := by
      obtain ⟨x, hx⟩ := surj a
      exact ⟨_, x, hx, rfl⟩
    obtain ⟨x, hx, he⟩ := Nat.find_spec h
    exact ⟨x, hx, fun y hy => he ▸ Nat.find_min' h ⟨y, hy, rfl⟩⟩
  choose s hs hmin using lifts
  refine ⟨s, hs, fun g => hmin _ g rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro R inv
    constructor
    · intro a b
      constructor
      · rintro ⟨x, y, hx, hy, hr⟩
        let k := s a * x⁻¹
        have hk : π k = 1 := by simp [k, hs, hx]
        refine ⟨k * y * (s b)⁻¹, ?_, ?_⟩
        · simp [hk, hy, hs]
        · simpa [k] using (inv k hk x y).mpr hr
      · rintro ⟨k, hk, hr⟩
        exact ⟨s a, k * s b, hs a, by simp [hk, hs], hr⟩
    · intro a b u v hu hv
      change _ ↔ π (u⁻¹ * v) = 1 ∧ R (s a) (u⁻¹ * v * s b)
      simpa [hu, hv, mul_assoc] using (inv u⁻¹ (by simp [hu]) (u * s a) (v * s b)).symm
  · intro a b
    rw [lee, hz]
    constructor
    · intro h
      exact inv_mul_eq_one.mp (by rw [← hs (a⁻¹ * b), h, map_one])
    · rintro rfl
      exact (hz _).mp (Nat.eq_zero_of_le_zero ((hmin _ 1 (by simp)).trans_eq ((hz 1).mpr rfl)))
  · have bound (a b : Q) : lee L s a b ≤ lee L s b a := by
      exact (hmin _ (s (b⁻¹ * a))⁻¹ (by simp [hs])).trans_eq (hi _)
    exact fun a b => le_antisymm (bound a b) (bound b a)
  · intro a b c
    exact (hmin _ (s (a⁻¹ * b) * s (b⁻¹ * c)) (by simp [hs, mul_assoc])).trans (hm _ _)
  · intro t ht htmin
    funext a b
    exact le_antisymm (by simpa [hs, lee] using htmin (s (a⁻¹ * b))) (hmin _ _ (ht _))
