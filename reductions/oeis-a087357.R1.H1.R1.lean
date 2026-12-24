import OMAReductions.R_oeis_a087357_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a087357.R1 at m = 1.
  Starting from state 0 = (2, ∅), nextExp (2, ∅) = 0 (since 2 + 2^0 = 3 is prime),
  so state 1 = (3, {0}); then nextExp (3, {0}) = 1 (since 3 + 2^1 = 5 is prime),
  so state 2 = (5, {1, 0}). Thus m = 0, 1 appear in (state 1).2 and (state 2).2.
  The leftover is every m > 1.
-/

namespace OMA.R_oeis_a087357_R1_H1_R1

open OMA.S_oeis_a087357

private lemma nextExp_0 : nextExp (2, ∅) = 0 := by
  unfold nextExp
  apply Nat.sInf_eq_zero.mpr
  left
  exact ⟨by simp, by norm_num⟩

private lemma state_1 : state 1 = (3, {0}) := by
  change (2 + 2 ^ nextExp (2, ∅), insert (nextExp (2, ∅)) ∅) = (3, {0})
  rw [nextExp_0]
  norm_num

private lemma nextExp_1 : nextExp (3, {0}) = 1 := by
  unfold nextExp
  apply le_antisymm
  · exact Nat.sInf_le ⟨by simp, by norm_num⟩
  · have hne : ({e : ℕ | e ∉ ({0} : Finset ℕ) ∧ (3 + 2 ^ e).Prime}).Nonempty :=
      ⟨1, by simp, by norm_num⟩
    apply le_csInf hne
    rintro e ⟨he, _⟩
    simp only [Finset.mem_singleton] at he
    omega

private lemma state_2 : state 2 = (5, {1, 0}) := by
  show ((state 1).1 + 2 ^ nextExp (state 1), insert (nextExp (state 1)) (state 1).2) = (5, {1, 0})
  rw [state_1, nextExp_1]
  norm_num

def H1 : Prop := ∀ m : ℕ, m ≤ 1 → ∃ n : ℕ, m ∈ (state n).2

def H2 : Prop := ∀ m : ℕ, 1 < m → ∃ n : ℕ, m ∈ (state n).2

theorem H1_holds : H1 := by
  intro m hm
  interval_cases m
  · exact ⟨1, by rw [state_1]; simp⟩
  · exact ⟨2, by rw [state_2]; simp⟩

theorem main : H1 → H2 → OMA.R_oeis_a087357_R1.H1 := by
  intro h1 h2 m
  rcases Nat.lt_or_ge 1 m with h | h
  · exact h2 m h
  · exact h1 m h

end OMA.R_oeis_a087357_R1_H1_R1
