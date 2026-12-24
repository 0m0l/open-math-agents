import OMAStatements.S_mo_473507
import Mathlib.Algebra.Group.Basic

theorem OMA.solution : type_of% @OMA.S_mo_473507.main := by
  intro M M' C C' P P' _ _ _ _ _ _ u v w u' v' w' m c p
    huv hvw hwu huv' hvw' hwu' hu hv hw n hm hmn hc hcn
  have ms : ∀ k, k ≤ n → Function.Surjective (m k) := by
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with h | rfl
    · exact (hm k h).2
    · exact hmn
  have ps : ∀ k, k ≤ n → Function.Surjective (p k) := by
    intro k hk y
    obtain ⟨x, hx⟩ := ms k hk (w' k y)
    have hux : u k x = 1 := by
      apply (hc k hk).1
      rw [hu, hx, map_one]
      exact (hwu' k _).2 ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := (hwu k x).1 hux
    have hd : w' k (y / p k z) = 1 := by
      rw [map_div, ← hw, hz, hx, div_eq_one]
    obtain ⟨b, hb⟩ := (hvw' k _).1 hd
    have cs : Function.Surjective (c (k + 1)) := by
      rcases Nat.lt_or_eq_of_le hk with h | rfl
      · exact (hc (k + 1) h).2
      · exact hcn
    obtain ⟨a, ha⟩ := cs b
    exact ⟨v k a * z, by rw [map_mul, hv, ha, hb, div_mul_cancel]⟩
  refine ⟨?_, ps n (Nat.le_refl n)⟩
  intro k hk
  refine ⟨?_, ps k (Nat.le_of_lt hk)⟩
  intro x y hxy
  have hd : p k (x / y) = 1 := by rw [map_div, div_eq_one, hxy]
  have hwxy : w k (x / y) = 1 := by
    apply (hm k hk).1
    rw [hw, hd, map_one, map_one]
  obtain ⟨a, ha⟩ := (hvw k _).1 hwxy
  have hva : v' k (c (k + 1) a) = 1 := by rw [← hv, ha, hd]
  obtain ⟨b, hb⟩ := (huv' k _).1 hva
  obtain ⟨t, ht⟩ := ms (k + 1) hk b
  have hut : u (k + 1) t = a := by
    apply (hc (k + 1) hk).1
    rw [hu, ht, hb]
  apply div_eq_one.mp
  rw [← ha]
  exact (huv k a).2 ⟨t, hut⟩
