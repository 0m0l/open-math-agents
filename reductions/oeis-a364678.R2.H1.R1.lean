import OMAReductions.R_oeis_a364678_R2
import Mathlib

/-!
  Threshold split for H1 of oeis-a364678.R2 at m = 0.
  For m = 0, n = 1 satisfies 1 ≤ 1 ≤ 2*(0+1)^4 and a 1 = 0 since Finset.Ioo 0 1 = ∅.
  The leftover is every m > 0.
-/

namespace OMA.R_oeis_a364678_R2_H1_R1

open OMA.S_oeis_a364678

def H1 : Prop := ∀ m : ℕ, m ≤ 0 → ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2 * (m + 1) ^ 4 ∧ a n = m

def H2 : Prop := ∀ m : ℕ, 0 < m → ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2 * (m + 1) ^ 4 ∧ a n = m

theorem H1_holds : H1 := by
  intro m hm
  have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
  subst hm0
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  unfold a
  have hIoo : Finset.Ioo 0 1 = ∅ := by decide
  have hset : {k : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Ioo 0 1 ∧ (∀ x ∈ S, Nat.Coprime x 1) ∧
      Admissible S ∧ S.card = k} = {0} := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, hS, _, _, rfl⟩
      rw [hIoo] at hS
      have hSe : S = ∅ := Finset.subset_empty.mp hS
      simp [hSe]
    · rintro rfl
      refine ⟨∅, Finset.empty_subset _, by simp, ?_, by simp⟩
      intro p hp
      exact ⟨0, hp.pos, by simp⟩
  rw [hset, csSup_singleton]

theorem main : H1 → H2 → OMA.R_oeis_a364678_R2.H1 := by
  intro h1 h2 m
  rcases Nat.lt_or_ge 0 m with h | h
  · exact h2 m h
  · exact h1 m h

end OMA.R_oeis_a364678_R2_H1_R1
