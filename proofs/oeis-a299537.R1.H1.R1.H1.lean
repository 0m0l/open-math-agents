import OMAReductions.R_oeis_a299537_R1_H1_R1
import Mathlib

open OMA.S_oeis_a299537

theorem OMA.solution : OMA.R_oeis_a299537_R1_H1_R1.H1 := by
  classical
  intro n _ _ ⟨⟨x, y⟩, hp, hle, hsq⟩
  obtain ⟨u, v, huv⟩ := Nat.eq_sq_add_sq_iff.mpr hsq
  change x ^ 2 + y ^ 2 ≤ n ^ 2 at hle
  change n ^ 2 - (x ^ 2 + y ^ 2) = u ^ 2 + v ^ 2 at huv
  have hpowers : (IsPow4 x ∨ IsPow4 y) ∧ IsPow4 (x + 3*y) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;>
      constructor
    all_goals first
      | left; first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
      | right; exact ⟨0, rfl⟩
      | first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
  obtain ⟨z, w, hzw, heq⟩ : ∃ z w : ℕ, z ≤ w ∧ x^2+y^2+z^2+w^2=n^2 := by
    rcases le_total u v with h|h
    · exact ⟨u,v,h,by omega⟩
    · exact ⟨v,u,h,by omega⟩
  have bound (i : ℕ) (h : i^2 ≤ n^2) : i < n+1 := by
    exact Nat.lt_succ_of_le (le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le n) h)
  apply Finset.card_pos.mpr
  refine ⟨(x,y,z,w), Finset.mem_filter.mpr ⟨?_, heq, hzw, hpowers⟩⟩
  simp only [Finset.mem_product, Finset.mem_range]
  exact ⟨bound x (by omega), bound y (by omega), bound z (by omega), bound w (by omega)⟩
