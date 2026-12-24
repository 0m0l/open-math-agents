import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R2_H1_R1
import Mathlib

/-! A forbidden pair is recovered from its first coordinate and the square root.
This bound applies to arbitrary subsets of the interval. -/

open Finset

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R2_H1_R1.H2 := by
  classical
  intro Y D S hd hs hprod hsize
  let P := D ×ˢ S
  let bad := fun a : ℕ × ℕ => ∃ u : ℕ, a.1 + a.2 = 16*u^2
  let root := fun a : ℕ × ℕ => Nat.sqrt ((a.1 + a.2) / 16)
  have he (a : ℕ × ℕ) (h : bad a) : a.1 + a.2 = 16 * (root a)^2 := by
    obtain ⟨u, hu⟩ := h
    simp only [root, hu, Nat.mul_div_cancel_left _ (show (0:ℕ) < 16 by decide),
      Nat.sqrt_eq']
  have hb : (P.filter bad).card ≤ (D ×ˢ range (Y.sqrt+1)).card := by
    apply card_le_card_of_injOn (fun a => (a.1, root a))
    · intro a ha
      obtain ⟨hm,h⟩ := mem_filter.mp ha
      obtain ⟨h₁,h₂⟩ := mem_product.mp hm
      refine mem_product.mpr ⟨h₁, mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_sqrt'.mpr ?_))⟩
      change (root a)^2 ≤ Y
      have := he a h
      have := hd _ h₁
      have := hs _ h₂
      omega
    · intro a ha b hb hab
      have ea := he a (mem_filter.mp ha).2
      have eb := he b (mem_filter.mp hb).2
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj hab
      rw [h₂] at ea
      exact Prod.ext h₁ (by omega)
  refine ⟨P.filter (fun a => ¬bad a), ?_, filter_subset _ _, ?_⟩
  · have hcard := card_filter_add_card_filter_not (s := P) bad
    dsimp only [P] at hcard hb ⊢
    rw [card_product] at hcard
    rw [card_product, card_range] at hb
    linarith only [hprod,hcard,hb,Nat.mul_le_mul_left D.card hsize]
  · intro a ha u hu
    exact (mem_filter.mp ha).2 ⟨u,hu⟩
