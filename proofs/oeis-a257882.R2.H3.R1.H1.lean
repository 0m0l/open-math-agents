import OMAReductions.R_oeis_a257882_R2_H3_R1
import Mathlib

-- Credit: @pankajarm. The initial triangular descent.
-- Uses @Brean0’s lemmas in @hafidh561’s reduction #162411.

open OMA.S_oeis_a257882
open OMA.R_oeis_a257882_R2.Kimberling

-- While the next triangular subtraction leaves a positive position, all
-- shorter negative differences have already been used, and the landing
-- position lies strictly below every earlier position.
theorem OMA.solution : OMA.R_oeis_a257882_R2_H3_R1.H1 := by
  intro a k h
  induction k with
  | zero =>
    constructor
    · change 2 * a = _
      simp
    · intro j hj
      have : j = 0 := by omega
      subst j
      change (0 : ℤ) = _
      simp
  | succ k ih =>
    rw [Int.natCast_succ] at h ⊢
    obtain ⟨hx,hy⟩ := ih (by nlinarith)
    have lower (i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) : x a 0 j ≤ x a 0 i := by
      induction j, hij using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ihj =>
        have := ihj (by omega)
        rw [x_add a 0 j,hy _ hj]
        omega
    let t := -((k : ℤ) + 1)
    have admissible : 1 - x a 0 k ≤ t := by
      unfold t
      nlinarith
    have neg : t < 0 := by unfold t; omega
    have freshD : ¬ ∃ i ≤ k, y a 0 i = t := by
      rintro ⟨i,hi,e⟩
      rw [hy i hi] at e
      unfold t at e
      omega
    have freshX : ¬ ∃ i ≤ k, x a 0 i = x a 0 k + t := by
      rintro ⟨i,hi,e⟩
      have := lower i k hi le_rfl
      omega
    have step_eq : y a 0 (k+1) = t := by
      rcases choices a 0 k with ⟨_,hn,hnew,_,opt⟩ | ⟨_,_,_,back,_⟩
      · have hle := opt t admissible neg freshD freshX
        by_contra ne
        let j := (-y a 0 (k+1)).toNat
        have hj : j ≤ k := by unfold j; unfold t at hle ne; omega
        exact hnew ⟨j,hj,by rw [hy j hj]; unfold j; omega⟩
      · exact (back t admissible neg freshD freshX).elim
    constructor
    · rw [x_add a 0 k, step_eq]
      unfold t
      linarith
    · intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hj'
      · rw [step_eq,Int.natCast_succ]
      · exact hy _ (by omega)
