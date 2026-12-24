import OMAReductions.R_oeis_a326410_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a326410.R1 at N = 0.
  For N ≤ 0, n = 1 is nonprime with N < 1, and its 8 adjacent cells in [1, 14)
  are {2, 3, 4, 5, 6, 7, 8, 9}, of which exactly 4 ({2, 3, 5, 7}) are prime.
  The leftover is every N > 0.
-/

namespace OMA.R_oeis_a326410_R1_H2_R1

open OMA.S_oeis_a326410

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 0 → ∃ n : ℕ, N < n ∧ ¬ n.Prime ∧ ∀ v : Fin 8 → ℕ,
    Function.Injective v →
    (∀ i, 1 ≤ v i) →
    (∀ i, v i < 4 * n + 10) →
    (∀ m : ℕ, adj m n ↔ ∃ i, v i = m) →
    (Finset.univ.filter fun i => (v i).Prime).card = 4

def H2 : Prop :=
  ∀ N : ℕ, 0 < N → ∃ n : ℕ, N < n ∧ ¬ n.Prime ∧ ∀ v : Fin 8 → ℕ,
    Function.Injective v →
    (∀ i, 1 ≤ v i) →
    (∀ i, v i < 4 * n + 10) →
    (∀ m : ℕ, adj m n ↔ ∃ i, v i = m) →
    (Finset.univ.filter fun i => (v i).Prime).card = 4

theorem H1_holds : H1 := by
  intro N hN
  refine ⟨1, by omega, by norm_num, ?_⟩
  intro v hinj hlo hhi hadj
  let S : Finset ℕ := {2, 3, 4, 5, 6, 7, 8, 9}
  have himg : Finset.image v Finset.univ = S := by
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [← hadj m]
    constructor
    · intro hm
      obtain ⟨i, rfl⟩ := (hadj m).mp hm
      have h1 := hlo i
      have h2 := hhi i
      have hcases : v i = 1 ∨ v i = 2 ∨ v i = 3 ∨ v i = 4 ∨ v i = 5 ∨ v i = 6 ∨
          v i = 7 ∨ v i = 8 ∨ v i = 9 ∨ v i = 10 ∨ v i = 11 ∨ v i = 12 ∨ v i = 13 := by omega
      rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        rw [h] at hm ⊢
      · exact absurd hm (by decide)
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · exact absurd hm (by decide)
      · exact absurd hm (by decide)
      · exact absurd hm (by decide)
      · exact absurd hm (by decide)
    · intro hm
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hcard_eq : (Finset.univ.filter fun i => (v i).Prime).card =
      ((Finset.image v Finset.univ).filter Nat.Prime).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
  rw [hcard_eq, himg]
  decide

theorem main : H1 → H2 → OMA.R_oeis_a326410_R1.H2 := by
  intro h1 h2 N
  rcases Nat.lt_or_ge 0 N with h | h
  · exact h2 N h
  · exact h1 N h

end OMA.R_oeis_a326410_R1_H2_R1
