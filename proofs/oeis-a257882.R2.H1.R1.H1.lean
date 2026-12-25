import OMAReductions.R_oeis_a257882_R2_H1_R1
import Mathlib

-- Credit: @pankajarm. A linear bound on the size of every move.
-- Uses @Brean0’s structural lemmas in @hafidh561’s reduction #162411.

open OMA.S_oeis_a257882
open OMA.R_oeis_a257882_R2.Kimberling
open Finset

-- @hafidh561's R2, building on @Brean0, provides the optimality in choices.
-- Avoid both signs at once. Only earlier positions matter since a nonzero
-- displacement cannot return to the current position.
private lemma free_magnitude (X Y : ℕ → ℤ) (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2*n+2 ∧ ∀ t : ℤ, t.natAbs = m →
      (¬ ∃ i ≤ n, Y i = t) ∧ (¬ ∃ i ≤ n, X i = X n + t) := by
  let D := (range (n+1)).image (fun i => (Y i).natAbs)
  let A := (range n).image (fun i => (X i - X n).natAbs)
  have hD : D.card ≤ n+1 := card_image_le.trans_eq (card_range (n+1))
  have hA : A.card ≤ n := card_image_le.trans_eq (card_range n)
  have h : (D ∪ A).card < (Ioc 0 (2*n+2)).card := by
    rw [Nat.card_Ioc]
    have := card_union_le D A
    omega
  obtain ⟨m,hm,hfree⟩ := exists_mem_notMem_of_card_lt_card h
  obtain ⟨hm0,hm1⟩ := mem_Ioc.mp hm
  refine ⟨m,hm0,hm1,?_⟩
  intro t ht
  constructor
  · rintro ⟨i,hi,e⟩
    apply hfree
    exact mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr (by omega),by simpa only [e] using ht⟩)
  · rintro ⟨i,hi,e⟩
    have hin : i < n := by
      by_contra hge
      have eq : i = n := by omega
      rw [eq] at e
      omega
    apply hfree
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr hin,by simpa only [e,add_sub_cancel_left] using ht⟩)

theorem OMA.solution : OMA.R_oeis_a257882_R2_H1_R1.H1 := by
  intro a d n
  obtain ⟨m,hm,hb,free⟩ := free_magnitude (x a d) (y a d) n
  rcases choices a d n with ⟨hlo,hneg,_,_,opt⟩ | ⟨hpos,_,_,_,opt⟩
  · rw [abs_of_neg hneg]
    by_cases h : 1 - x a d n ≤ -(m : ℤ)
    · obtain ⟨hy,hx⟩ := free (-(m : ℤ)) (by simp)
      have := opt _ h (by omega) hy hx
      omega
    · omega
  · rw [abs_of_pos hpos]
    obtain ⟨hy,hx⟩ := free (m : ℤ) (by simp)
    have := opt _ (by omega) hy hx
    omega
