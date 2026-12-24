import OMAStatements.S_mo_392505
import Mathlib
open OMA.S_mo_392505 in
theorem OMA.solution : type_of% @OMA.S_mo_392505.main := by
  intro K _
  refine ⟨?_, ?_⟩
  · intro A B C D _ _ _ _ _ _ _ _ d e f g v w h k hf hv ⟨h1, h2⟩ ⟨k1, k2⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro a
      simp only [LinearMap.sub_apply, LinearMap.comp_apply]
      rw [h1, ← hf, k1, sub_self]
    · intro b
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
      rw [hf, h2, k2, sub_self]
    · intro a
      simp only [LinearMap.sub_apply, LinearMap.comp_apply]
      rw [k1, ← hv, h1, sub_self]
    · intro b
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
      rw [hv, k2, h2, sub_self]
    · intro u t
      simp only [Witness, Coherent, Descends, LinearMap.add_apply, map_add, h1, h2, k1, k2, add_eq_left]
      have e1 : ∀ b, (f (h b) + f (u b) = k (g b) + t (g b)) ↔ (f (h b) - k (g b) = t (g b) - f (u b)) := by
        intro b
        rw [sub_eq_sub_iff_add_eq_add, add_comm (t (g b))]
      have e2 : ∀ z, (v (k z) + v (t z) = h (w z) + u (w z)) ↔ (v (k z) - h (w z) = u (w z) - v (t z)) := by
        intro z
        rw [sub_eq_sub_iff_add_eq_add, add_comm (u (w z))]
      simp only [e1, e2]
  · refine ⟨LinearMap.id, 0, 0, 0, LinearMap.id, 0, ?_, ?_, ?_⟩
    · simp [Witness]
    · simp [Witness]
    · intro hc
      have := hc.1 1
      simp at this
