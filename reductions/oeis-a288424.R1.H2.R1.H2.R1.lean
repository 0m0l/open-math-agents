import OMAReductions.R_oeis_a288424_R1_H2_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a288424.R1.H2.R1 at C = 0.
  For C ≤ 0, n = 2 has lead 2 = val 3 = 3 > 2 + 0, verified by direct computation of
  the first 4 entries of st: (0,0,0), (1,0,1), (1,1,2), (2,0,3).
  The leftover is every C > 0.
-/

namespace OMA.R_oeis_a288424_R1_H2_R1_H2_R1

open OMA.S_oeis_a288424

def H1 : Prop :=
  ∀ C : ℕ, C ≤ 0 → ∃ n : ℕ, n + C < lead n ∨
    ∃ m : ℕ, m + C ≤ n ∧ ∀ i ≤ n, lead i ≠ m

def H2 : Prop :=
  ∀ C : ℕ, 0 < C → ∃ n : ℕ, n + C < lead n ∨
    ∃ m : ℕ, m + C ≤ n ∧ ∀ i ≤ n, lead i ≠ m

private lemma next_0 : next [] (0, 0) = 0 := by
  unfold next
  apply le_antisymm
  · apply Nat.sInf_le; simp
  · exact Nat.zero_le _

private lemma next_1 : next [(0, 0, 0)] (1, 0) = 1 := by
  unfold next
  apply le_antisymm
  · apply Nat.sInf_le
    intro e he _; simp at he; subst he; norm_num
  · apply le_csInf
    · exact ⟨1, fun e he _ => by simp at he; subst he; norm_num⟩
    · intro m hm
      by_contra hlt
      have hm0 : m = 0 := by omega
      subst hm0
      exact hm (0, 0, 0) (by simp) (by simp [onLine]) rfl

private lemma next_2 : next [(1, 0, 1), (0, 0, 0)] (1, 1) = 2 := by
  unfold next
  apply le_antisymm
  · apply Nat.sInf_le
    intro e he _
    simp at he; rcases he with rfl | rfl <;> norm_num
  · apply le_csInf
    · exact ⟨2, fun e he _ => by simp at he; rcases he with rfl | rfl <;> norm_num⟩
    · intro m hm
      by_contra hlt
      have hcases : m = 0 ∨ m = 1 := by omega
      rcases hcases with rfl | rfl
      · exact hm (0, 0, 0) (by simp) (by simp [onLine]) rfl
      · exact hm (1, 0, 1) (by simp) (by simp [onLine]) rfl

private lemma next_3 : next [(1, 1, 2), (1, 0, 1), (0, 0, 0)] (2, 0) = 3 := by
  unfold next
  apply le_antisymm
  · apply Nat.sInf_le
    intro e he _
    simp at he; rcases he with rfl | rfl | rfl <;> norm_num
  · apply le_csInf
    · exact ⟨3, fun e he _ => by simp at he; rcases he with rfl | rfl | rfl <;> norm_num⟩
    · intro m hm
      by_contra hlt
      have hcases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact hm (0, 0, 0) (by simp) (by simp [onLine]) rfl
      · exact hm (1, 0, 1) (by simp) (by simp [onLine]) rfl
      · exact hm (1, 1, 2) (by simp) (by simp [onLine]) rfl

theorem H1_holds : H1 := by
  intro C hC
  refine ⟨2, Or.inl ?_⟩
  have hlead2 : lead 2 = 3 := by
    change val 3 = 3
    unfold val
    have hst3 : st 3 = [(1, 1, 2), (1, 0, 1), (0, 0, 0)] := by
      simp [st, pos, nextPos, next_0, next_1, next_2]
    have hpos3 : pos 3 = (2, 0) := by decide
    rw [hst3, hpos3]
    exact next_3
  omega

theorem main : H1 → H2 → OMA.R_oeis_a288424_R1_H2_R1.H2 := by
  intro h1 h2 C
  rcases Nat.lt_or_ge 0 C with h | h
  · exact h2 C h
  · exact h1 C h

end OMA.R_oeis_a288424_R1_H2_R1_H2_R1
