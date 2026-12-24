import OMAReductions.R_oeis_a131389_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a131389.R1 at k = 0.
  From state 0 = ([1], [0]), step 1 produces state 1 = ([2, 1], [1, 0]),
  so d 2 = 1 = 2 * 0 + 1. The leftover is every k > 0.
-/

namespace OMA.R_oeis_a131389_R1_H1_R1

open OMA.S_oeis_a131389

private lemma state_1 : state 1 = ([2, 1], [1, 0]) := by
  simp only [state, step, List.headD_cons]
  split_ifs with hS
  · exfalso
    simp at hS
  · have hh : sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ ([0] : List ℤ) ∧ (1 : ℤ) + (h : ℤ) ∉ ([1] : List ℤ)} = 1 := by
      apply le_antisymm
      · exact Nat.sInf_le ⟨by norm_num, by decide, by decide⟩
      · have hne : ({h : ℕ | 0 < h ∧ (h : ℤ) ∉ ([0] : List ℤ) ∧ (1 : ℤ) + (h : ℤ) ∉ ([1] : List ℤ)}).Nonempty :=
          ⟨1, by norm_num, by decide, by decide⟩
        apply le_csInf hne
        rintro h ⟨hh0, _, _⟩
        omega
    rw [hh]
    norm_num

def H1 : Prop := ∀ k : ℕ, k ≤ 0 → ∃ n : ℕ, 1 ≤ n ∧ d n = 2 * (k : ℤ) + 1

def H2 : Prop := ∀ k : ℕ, 0 < k → ∃ n : ℕ, 1 ≤ n ∧ d n = 2 * (k : ℤ) + 1

theorem H1_holds : H1 := by
  intro k hk
  have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
  subst hk0
  refine ⟨2, by norm_num, ?_⟩
  simp [d, state_1]

theorem main : H1 → H2 → OMA.R_oeis_a131389_R1.H1 := by
  intro h1 h2 k
  rcases Nat.lt_or_ge 0 k with h | h
  · exact h2 k h
  · exact h1 k h

end OMA.R_oeis_a131389_R1_H1_R1
