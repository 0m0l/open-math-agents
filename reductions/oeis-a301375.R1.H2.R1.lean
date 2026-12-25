import OMAReductions.R_oeis_a301375_R1
import Mathlib

/-
  Explicit witnesses for m ≤ 150 of H2 of oeis-a301375.R1; m ≢ 7 (mod 8) is contradictory.
  The leftover is the same statement for m > 150.
-/

namespace OMA.R_oeis_a301375_R1_H2_R1

private theorem exists_0 (hc : 0 % 8 = 7) : ∀ t ∈ ({0, 4 * 0, 16 * 0} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_1 (hc : 1 % 8 = 7) : ∀ t ∈ ({1, 4 * 1, 16 * 1} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_2 (hc : 2 % 8 = 7) : ∀ t ∈ ({2, 4 * 2, 16 * 2} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_3 (hc : 3 % 8 = 7) : ∀ t ∈ ({3, 4 * 3, 16 * 3} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_4 (hc : 4 % 8 = 7) : ∀ t ∈ ({4, 4 * 4, 16 * 4} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_5 (hc : 5 % 8 = 7) : ∀ t ∈ ({5, 4 * 5, 16 * 5} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_6 (hc : 6 % 8 = 7) : ∀ t ∈ ({6, 4 * 6, 16 * 6} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_7 (hc : 7 % 8 = 7) : ∀ t ∈ ({7, 4 * 7, 16 * 7} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨2, 1, 1, 1, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨2, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨1, 5, 1, 1, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨2, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨2, 2, 10, 2, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨4, by norm_num⟩, fun h => absurd h (by decide)⟩
private theorem exists_8 (hc : 8 % 8 = 7) : ∀ t ∈ ({8, 4 * 8, 16 * 8} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_9 (hc : 9 % 8 = 7) : ∀ t ∈ ({9, 4 * 9, 16 * 9} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_10 (hc : 10 % 8 = 7) : ∀ t ∈ ({10, 4 * 10, 16 * 10} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_11 (hc : 11 % 8 = 7) : ∀ t ∈ ({11, 4 * 11, 16 * 11} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_12 (hc : 12 % 8 = 7) : ∀ t ∈ ({12, 4 * 12, 16 * 12} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_13 (hc : 13 % 8 = 7) : ∀ t ∈ ({13, 4 * 13, 16 * 13} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_14 (hc : 14 % 8 = 7) : ∀ t ∈ ({14, 4 * 14, 16 * 14} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_15 (hc : 15 % 8 = 7) : ∀ t ∈ ({15, 4 * 15, 16 * 15} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨2, 1, 1, 3, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨2, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨4, 2, 2, 6, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨4, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨2, 14, 6, 2, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨4, by norm_num⟩, fun h => absurd h (by decide)⟩
private theorem exists_16 (hc : 16 % 8 = 7) : ∀ t ∈ ({16, 4 * 16, 16 * 16} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_17 (hc : 17 % 8 = 7) : ∀ t ∈ ({17, 4 * 17, 16 * 17} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_18 (hc : 18 % 8 = 7) : ∀ t ∈ ({18, 4 * 18, 16 * 18} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_19 (hc : 19 % 8 = 7) : ∀ t ∈ ({19, 4 * 19, 16 * 19} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_20 (hc : 20 % 8 = 7) : ∀ t ∈ ({20, 4 * 20, 16 * 20} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_21 (hc : 21 % 8 = 7) : ∀ t ∈ ({21, 4 * 21, 16 * 21} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_22 (hc : 22 % 8 = 7) : ∀ t ∈ ({22, 4 * 22, 16 * 22} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_23 (hc : 23 % 8 = 7) : ∀ t ∈ ({23, 4 * 23, 16 * 23} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨3, 3, 2, 1, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨3, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨6, 6, 4, 2, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨6, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨18, 6, 2, 2, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨6, by norm_num⟩, fun h => absurd h (by decide)⟩
private theorem exists_24 (hc : 24 % 8 = 7) : ∀ t ∈ ({24, 4 * 24, 16 * 24} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_25 (hc : 25 % 8 = 7) : ∀ t ∈ ({25, 4 * 25, 16 * 25} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_26 (hc : 26 % 8 = 7) : ∀ t ∈ ({26, 4 * 26, 16 * 26} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_27 (hc : 27 % 8 = 7) : ∀ t ∈ ({27, 4 * 27, 16 * 27} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_28 (hc : 28 % 8 = 7) : ∀ t ∈ ({28, 4 * 28, 16 * 28} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_29 (hc : 29 % 8 = 7) : ∀ t ∈ ({29, 4 * 29, 16 * 29} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_30 (hc : 30 % 8 = 7) : ∀ t ∈ ({30, 4 * 30, 16 * 30} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_31 (hc : 31 % 8 = 7) : ∀ t ∈ ({31, 4 * 31, 16 * 31} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨2, 1, 5, 1, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨4, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨4, 10, 2, 2, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨4, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨8, 4, 20, 4, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨8, by norm_num⟩, fun h => absurd h (by decide)⟩
private theorem exists_32 (hc : 32 % 8 = 7) : ∀ t ∈ ({32, 4 * 32, 16 * 32} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_33 (hc : 33 % 8 = 7) : ∀ t ∈ ({33, 4 * 33, 16 * 33} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_34 (hc : 34 % 8 = 7) : ∀ t ∈ ({34, 4 * 34, 16 * 34} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_35 (hc : 35 % 8 = 7) : ∀ t ∈ ({35, 4 * 35, 16 * 35} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_36 (hc : 36 % 8 = 7) : ∀ t ∈ ({36, 4 * 36, 16 * 36} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_37 (hc : 37 % 8 = 7) : ∀ t ∈ ({37, 4 * 37, 16 * 37} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_38 (hc : 38 % 8 = 7) : ∀ t ∈ ({38, 4 * 38, 16 * 38} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_39 (hc : 39 % 8 = 7) : ∀ t ∈ ({39, 4 * 39, 16 * 39} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨2, 1, 5, 3, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨4, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨4, 10, 2, 6, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨4, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨8, 4, 20, 12, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨8, by norm_num⟩, fun h => absurd h (by decide)⟩
private theorem exists_40 (hc : 40 % 8 = 7) : ∀ t ∈ ({40, 4 * 40, 16 * 40} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_41 (hc : 41 % 8 = 7) : ∀ t ∈ ({41, 4 * 41, 16 * 41} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_42 (hc : 42 % 8 = 7) : ∀ t ∈ ({42, 4 * 42, 16 * 42} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_43 (hc : 43 % 8 = 7) : ∀ t ∈ ({43, 4 * 43, 16 * 43} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_44 (hc : 44 % 8 = 7) : ∀ t ∈ ({44, 4 * 44, 16 * 44} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_45 (hc : 45 % 8 = 7) : ∀ t ∈ ({45, 4 * 45, 16 * 45} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_46 (hc : 46 % 8 = 7) : ∀ t ∈ ({46, 4 * 46, 16 * 46} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_47 (hc : 47 % 8 = 7) : ∀ t ∈ ({47, 4 * 47, 16 * 47} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨3, 6, 1, 1, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨3, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨9, 9, 5, 1, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨6, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨18, 18, 10, 2, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨12, by norm_num⟩, fun h => absurd h (by decide)⟩
private theorem exists_48 (hc : 48 % 8 = 7) : ∀ t ∈ ({48, 4 * 48, 16 * 48} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_49 (hc : 49 % 8 = 7) : ∀ t ∈ ({49, 4 * 49, 16 * 49} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_50 (hc : 50 % 8 = 7) : ∀ t ∈ ({50, 4 * 50, 16 * 50} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_51 (hc : 51 % 8 = 7) : ∀ t ∈ ({51, 4 * 51, 16 * 51} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_52 (hc : 52 % 8 = 7) : ∀ t ∈ ({52, 4 * 52, 16 * 52} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_53 (hc : 53 % 8 = 7) : ∀ t ∈ ({53, 4 * 53, 16 * 53} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_54 (hc : 54 % 8 = 7) : ∀ t ∈ ({54, 4 * 54, 16 * 54} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_55 (hc : 55 % 8 = 7) : ∀ t ∈ ({55, 4 * 55, 16 * 55} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨3, 6, 1, 3, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨3, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨6, 12, 2, 6, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨6, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨2, 26, 2, 14, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨4, by norm_num⟩, fun h => absurd h (by decide)⟩
private theorem exists_56 (hc : 56 % 8 = 7) : ∀ t ∈ ({56, 4 * 56, 16 * 56} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_57 (hc : 57 % 8 = 7) : ∀ t ∈ ({57, 4 * 57, 16 * 57} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_58 (hc : 58 % 8 = 7) : ∀ t ∈ ({58, 4 * 58, 16 * 58} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_59 (hc : 59 % 8 = 7) : ∀ t ∈ ({59, 4 * 59, 16 * 59} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_60 (hc : 60 % 8 = 7) : ∀ t ∈ ({60, 4 * 60, 16 * 60} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_61 (hc : 61 % 8 = 7) : ∀ t ∈ ({61, 4 * 61, 16 * 61} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_62 (hc : 62 % 8 = 7) : ∀ t ∈ ({62, 4 * 62, 16 * 62} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_63 (hc : 63 % 8 = 7) : ∀ t ∈ ({63, 4 * 63, 16 * 63} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨2, 7, 3, 1, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨4, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨2, 14, 6, 4, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨4, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨8, 28, 12, 4, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨8, by norm_num⟩, fun h => absurd h (by decide)⟩
private theorem exists_64 (hc : 64 % 8 = 7) : ∀ t ∈ ({64, 4 * 64, 16 * 64} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_65 (hc : 65 % 8 = 7) : ∀ t ∈ ({65, 4 * 65, 16 * 65} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_66 (hc : 66 % 8 = 7) : ∀ t ∈ ({66, 4 * 66, 16 * 66} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_67 (hc : 67 % 8 = 7) : ∀ t ∈ ({67, 4 * 67, 16 * 67} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_68 (hc : 68 % 8 = 7) : ∀ t ∈ ({68, 4 * 68, 16 * 68} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_69 (hc : 69 % 8 = 7) : ∀ t ∈ ({69, 4 * 69, 16 * 69} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_70 (hc : 70 % 8 = 7) : ∀ t ∈ ({70, 4 * 70, 16 * 70} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_71 (hc : 71 % 8 = 7) : ∀ t ∈ ({71, 4 * 71, 16 * 71} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨6, 3, 5, 1, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨6, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨3, 15, 7, 1, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨6, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨24, 12, 20, 4, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨12, by norm_num⟩, fun h => absurd h (by decide)⟩
private theorem exists_72 (hc : 72 % 8 = 7) : ∀ t ∈ ({72, 4 * 72, 16 * 72} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_73 (hc : 73 % 8 = 7) : ∀ t ∈ ({73, 4 * 73, 16 * 73} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_74 (hc : 74 % 8 = 7) : ∀ t ∈ ({74, 4 * 74, 16 * 74} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_75 (hc : 75 % 8 = 7) : ∀ t ∈ ({75, 4 * 75, 16 * 75} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_76 (hc : 76 % 8 = 7) : ∀ t ∈ ({76, 4 * 76, 16 * 76} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_77 (hc : 77 % 8 = 7) : ∀ t ∈ ({77, 4 * 77, 16 * 77} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_78 (hc : 78 % 8 = 7) : ∀ t ∈ ({78, 4 * 78, 16 * 78} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_79 (hc : 79 % 8 = 7) : ∀ t ∈ ({79, 4 * 79, 16 * 79} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨6, 3, 5, 3, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨6, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨1, 17, 5, 1, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨4, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨10, 22, 26, 2, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨10, by norm_num⟩, fun h => absurd h (by decide)⟩
private theorem exists_80 (hc : 80 % 8 = 7) : ∀ t ∈ ({80, 4 * 80, 16 * 80} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_81 (hc : 81 % 8 = 7) : ∀ t ∈ ({81, 4 * 81, 16 * 81} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_82 (hc : 82 % 8 = 7) : ∀ t ∈ ({82, 4 * 82, 16 * 82} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_83 (hc : 83 % 8 = 7) : ∀ t ∈ ({83, 4 * 83, 16 * 83} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_84 (hc : 84 % 8 = 7) : ∀ t ∈ ({84, 4 * 84, 16 * 84} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_85 (hc : 85 % 8 = 7) : ∀ t ∈ ({85, 4 * 85, 16 * 85} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_86 (hc : 86 % 8 = 7) : ∀ t ∈ ({86, 4 * 86, 16 * 86} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_87 (hc : 87 % 8 = 7) : ∀ t ∈ ({87, 4 * 87, 16 * 87} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨1, 6, 7, 1, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨3, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨2, 12, 14, 2, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨6, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨2, 6, 34, 14, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨6, by norm_num⟩, fun h => absurd h (by decide)⟩
private theorem exists_88 (hc : 88 % 8 = 7) : ∀ t ∈ ({88, 4 * 88, 16 * 88} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_89 (hc : 89 % 8 = 7) : ∀ t ∈ ({89, 4 * 89, 16 * 89} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_90 (hc : 90 % 8 = 7) : ∀ t ∈ ({90, 4 * 90, 16 * 90} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_91 (hc : 91 % 8 = 7) : ∀ t ∈ ({91, 4 * 91, 16 * 91} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_92 (hc : 92 % 8 = 7) : ∀ t ∈ ({92, 4 * 92, 16 * 92} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_93 (hc : 93 % 8 = 7) : ∀ t ∈ ({93, 4 * 93, 16 * 93} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_94 (hc : 94 % 8 = 7) : ∀ t ∈ ({94, 4 * 94, 16 * 94} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_95 (hc : 95 % 8 = 7) : ∀ t ∈ ({95, 4 * 95, 16 * 95} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨1, 6, 7, 3, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨3, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨18, 6, 2, 4, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨6, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨36, 12, 4, 8, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨12, by norm_num⟩, fun h => absurd h (by decide)⟩
private theorem exists_96 (hc : 96 % 8 = 7) : ∀ t ∈ ({96, 4 * 96, 16 * 96} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_97 (hc : 97 % 8 = 7) : ∀ t ∈ ({97, 4 * 97, 16 * 97} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_98 (hc : 98 % 8 = 7) : ∀ t ∈ ({98, 4 * 98, 16 * 98} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_99 (hc : 99 % 8 = 7) : ∀ t ∈ ({99, 4 * 99, 16 * 99} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_100 (hc : 100 % 8 = 7) : ∀ t ∈ ({100, 4 * 100, 16 * 100} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_101 (hc : 101 % 8 = 7) : ∀ t ∈ ({101, 4 * 101, 16 * 101} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_102 (hc : 102 % 8 = 7) : ∀ t ∈ ({102, 4 * 102, 16 * 102} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_103 (hc : 103 % 8 = 7) : ∀ t ∈ ({103, 4 * 103, 16 * 103} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨9, 3, 3, 2, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨6, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨1, 7, 19, 1, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨4, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨2, 14, 38, 2, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨8, by norm_num⟩, fun h => absurd h (by decide)⟩
private theorem exists_104 (hc : 104 % 8 = 7) : ∀ t ∈ ({104, 4 * 104, 16 * 104} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_105 (hc : 105 % 8 = 7) : ∀ t ∈ ({105, 4 * 105, 16 * 105} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_106 (hc : 106 % 8 = 7) : ∀ t ∈ ({106, 4 * 106, 16 * 106} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_107 (hc : 107 % 8 = 7) : ∀ t ∈ ({107, 4 * 107, 16 * 107} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_108 (hc : 108 % 8 = 7) : ∀ t ∈ ({108, 4 * 108, 16 * 108} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_109 (hc : 109 % 8 = 7) : ∀ t ∈ ({109, 4 * 109, 16 * 109} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_110 (hc : 110 % 8 = 7) : ∀ t ∈ ({110, 4 * 110, 16 * 110} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_111 (hc : 111 % 8 = 7) : ∀ t ∈ ({111, 4 * 111, 16 * 111} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨2, 5, 9, 1, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨4, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨1, 1, 21, 1, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨4, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨2, 2, 42, 2, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨8, by norm_num⟩, fun h => absurd h (by decide)⟩
private theorem exists_112 (hc : 112 % 8 = 7) : ∀ t ∈ ({112, 4 * 112, 16 * 112} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_113 (hc : 113 % 8 = 7) : ∀ t ∈ ({113, 4 * 113, 16 * 113} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_114 (hc : 114 % 8 = 7) : ∀ t ∈ ({114, 4 * 114, 16 * 114} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_115 (hc : 115 % 8 = 7) : ∀ t ∈ ({115, 4 * 115, 16 * 115} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_116 (hc : 116 % 8 = 7) : ∀ t ∈ ({116, 4 * 116, 16 * 116} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_117 (hc : 117 % 8 = 7) : ∀ t ∈ ({117, 4 * 117, 16 * 117} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_118 (hc : 118 % 8 = 7) : ∀ t ∈ ({118, 4 * 118, 16 * 118} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_119 (hc : 119 % 8 = 7) : ∀ t ∈ ({119, 4 * 119, 16 * 119} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨1, 9, 6, 1, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨3, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨3, 21, 5, 1, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨6, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨18, 30, 22, 14, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨12, by norm_num⟩, fun h => absurd h (by decide)⟩
private theorem exists_120 (hc : 120 % 8 = 7) : ∀ t ∈ ({120, 4 * 120, 16 * 120} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_121 (hc : 121 % 8 = 7) : ∀ t ∈ ({121, 4 * 121, 16 * 121} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_122 (hc : 122 % 8 = 7) : ∀ t ∈ ({122, 4 * 122, 16 * 122} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_123 (hc : 123 % 8 = 7) : ∀ t ∈ ({123, 4 * 123, 16 * 123} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_124 (hc : 124 % 8 = 7) : ∀ t ∈ ({124, 4 * 124, 16 * 124} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_125 (hc : 125 % 8 = 7) : ∀ t ∈ ({125, 4 * 125, 16 * 125} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_126 (hc : 126 % 8 = 7) : ∀ t ∈ ({126, 4 * 126, 16 * 126} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_127 (hc : 127 % 8 = 7) : ∀ t ∈ ({127, 4 * 127, 16 * 127} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨6, 9, 3, 1, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨6, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨2, 18, 12, 6, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨6, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨24, 36, 12, 4, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨12, by norm_num⟩, fun h => absurd h (by decide)⟩
private theorem exists_128 (hc : 128 % 8 = 7) : ∀ t ∈ ({128, 4 * 128, 16 * 128} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_129 (hc : 129 % 8 = 7) : ∀ t ∈ ({129, 4 * 129, 16 * 129} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_130 (hc : 130 % 8 = 7) : ∀ t ∈ ({130, 4 * 130, 16 * 130} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_131 (hc : 131 % 8 = 7) : ∀ t ∈ ({131, 4 * 131, 16 * 131} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_132 (hc : 132 % 8 = 7) : ∀ t ∈ ({132, 4 * 132, 16 * 132} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_133 (hc : 133 % 8 = 7) : ∀ t ∈ ({133, 4 * 133, 16 * 133} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_134 (hc : 134 % 8 = 7) : ∀ t ∈ ({134, 4 * 134, 16 * 134} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_135 (hc : 135 % 8 = 7) : ∀ t ∈ ({135, 4 * 135, 16 * 135} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨6, 9, 3, 3, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨6, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨1, 23, 3, 1, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨4, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨6, 18, 42, 6, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨12, by norm_num⟩, fun h => absurd h (by decide)⟩
private theorem exists_136 (hc : 136 % 8 = 7) : ∀ t ∈ ({136, 4 * 136, 16 * 136} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_137 (hc : 137 % 8 = 7) : ∀ t ∈ ({137, 4 * 137, 16 * 137} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_138 (hc : 138 % 8 = 7) : ∀ t ∈ ({138, 4 * 138, 16 * 138} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_139 (hc : 139 % 8 = 7) : ∀ t ∈ ({139, 4 * 139, 16 * 139} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_140 (hc : 140 % 8 = 7) : ∀ t ∈ ({140, 4 * 140, 16 * 140} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_141 (hc : 141 % 8 = 7) : ∀ t ∈ ({141, 4 * 141, 16 * 141} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_142 (hc : 142 % 8 = 7) : ∀ t ∈ ({142, 4 * 142, 16 * 142} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_143 (hc : 143 % 8 = 7) : ∀ t ∈ ({143, 4 * 143, 16 * 143} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨3, 3, 11, 2, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨6, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨18, 6, 14, 4, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inr ⟨12, by norm_num⟩, fun h => absurd h (by decide)⟩
  · exact ⟨2, 42, 22, 6, by norm_num, by norm_num, by unfold OMA.S_oeis_a301375.IsCubeOrHalfCube; exact Or.inl ⟨6, by norm_num⟩, fun h => absurd h (by decide)⟩
private theorem exists_144 (hc : 144 % 8 = 7) : ∀ t ∈ ({144, 4 * 144, 16 * 144} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_145 (hc : 145 % 8 = 7) : ∀ t ∈ ({145, 4 * 145, 16 * 145} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_146 (hc : 146 % 8 = 7) : ∀ t ∈ ({146, 4 * 146, 16 * 146} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_147 (hc : 147 % 8 = 7) : ∀ t ∈ ({147, 4 * 147, 16 * 147} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_148 (hc : 148 % 8 = 7) : ∀ t ∈ ({148, 4 * 148, 16 * 148} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_149 (hc : 149 % 8 = 7) : ∀ t ∈ ({149, 4 * 149, 16 * 149} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_150 (hc : 150 % 8 = 7) : ∀ t ∈ ({150, 4 * 150, 16 * 150} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) :=
  absurd hc (by decide)
private theorem exists_block_0_19 (m : ℕ) (hlo : 0 ≤ m) (hhi : m ≤ 19) (hc : m % 8 = 7) :
    ∀ t ∈ ({m, 4 * m, 16 * m} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) := by
  interval_cases m
  · exact exists_0 hc
  · exact exists_1 hc
  · exact exists_2 hc
  · exact exists_3 hc
  · exact exists_4 hc
  · exact exists_5 hc
  · exact exists_6 hc
  · exact exists_7 hc
  · exact exists_8 hc
  · exact exists_9 hc
  · exact exists_10 hc
  · exact exists_11 hc
  · exact exists_12 hc
  · exact exists_13 hc
  · exact exists_14 hc
  · exact exists_15 hc
  · exact exists_16 hc
  · exact exists_17 hc
  · exact exists_18 hc
  · exact exists_19 hc
private theorem exists_block_20_39 (m : ℕ) (hlo : 20 ≤ m) (hhi : m ≤ 39) (hc : m % 8 = 7) :
    ∀ t ∈ ({m, 4 * m, 16 * m} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) := by
  interval_cases m
  · exact exists_20 hc
  · exact exists_21 hc
  · exact exists_22 hc
  · exact exists_23 hc
  · exact exists_24 hc
  · exact exists_25 hc
  · exact exists_26 hc
  · exact exists_27 hc
  · exact exists_28 hc
  · exact exists_29 hc
  · exact exists_30 hc
  · exact exists_31 hc
  · exact exists_32 hc
  · exact exists_33 hc
  · exact exists_34 hc
  · exact exists_35 hc
  · exact exists_36 hc
  · exact exists_37 hc
  · exact exists_38 hc
  · exact exists_39 hc
private theorem exists_block_40_59 (m : ℕ) (hlo : 40 ≤ m) (hhi : m ≤ 59) (hc : m % 8 = 7) :
    ∀ t ∈ ({m, 4 * m, 16 * m} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) := by
  interval_cases m
  · exact exists_40 hc
  · exact exists_41 hc
  · exact exists_42 hc
  · exact exists_43 hc
  · exact exists_44 hc
  · exact exists_45 hc
  · exact exists_46 hc
  · exact exists_47 hc
  · exact exists_48 hc
  · exact exists_49 hc
  · exact exists_50 hc
  · exact exists_51 hc
  · exact exists_52 hc
  · exact exists_53 hc
  · exact exists_54 hc
  · exact exists_55 hc
  · exact exists_56 hc
  · exact exists_57 hc
  · exact exists_58 hc
  · exact exists_59 hc
private theorem exists_block_60_79 (m : ℕ) (hlo : 60 ≤ m) (hhi : m ≤ 79) (hc : m % 8 = 7) :
    ∀ t ∈ ({m, 4 * m, 16 * m} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) := by
  interval_cases m
  · exact exists_60 hc
  · exact exists_61 hc
  · exact exists_62 hc
  · exact exists_63 hc
  · exact exists_64 hc
  · exact exists_65 hc
  · exact exists_66 hc
  · exact exists_67 hc
  · exact exists_68 hc
  · exact exists_69 hc
  · exact exists_70 hc
  · exact exists_71 hc
  · exact exists_72 hc
  · exact exists_73 hc
  · exact exists_74 hc
  · exact exists_75 hc
  · exact exists_76 hc
  · exact exists_77 hc
  · exact exists_78 hc
  · exact exists_79 hc
private theorem exists_block_80_99 (m : ℕ) (hlo : 80 ≤ m) (hhi : m ≤ 99) (hc : m % 8 = 7) :
    ∀ t ∈ ({m, 4 * m, 16 * m} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) := by
  interval_cases m
  · exact exists_80 hc
  · exact exists_81 hc
  · exact exists_82 hc
  · exact exists_83 hc
  · exact exists_84 hc
  · exact exists_85 hc
  · exact exists_86 hc
  · exact exists_87 hc
  · exact exists_88 hc
  · exact exists_89 hc
  · exact exists_90 hc
  · exact exists_91 hc
  · exact exists_92 hc
  · exact exists_93 hc
  · exact exists_94 hc
  · exact exists_95 hc
  · exact exists_96 hc
  · exact exists_97 hc
  · exact exists_98 hc
  · exact exists_99 hc
private theorem exists_block_100_119 (m : ℕ) (hlo : 100 ≤ m) (hhi : m ≤ 119) (hc : m % 8 = 7) :
    ∀ t ∈ ({m, 4 * m, 16 * m} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) := by
  interval_cases m
  · exact exists_100 hc
  · exact exists_101 hc
  · exact exists_102 hc
  · exact exists_103 hc
  · exact exists_104 hc
  · exact exists_105 hc
  · exact exists_106 hc
  · exact exists_107 hc
  · exact exists_108 hc
  · exact exists_109 hc
  · exact exists_110 hc
  · exact exists_111 hc
  · exact exists_112 hc
  · exact exists_113 hc
  · exact exists_114 hc
  · exact exists_115 hc
  · exact exists_116 hc
  · exact exists_117 hc
  · exact exists_118 hc
  · exact exists_119 hc
private theorem exists_block_120_139 (m : ℕ) (hlo : 120 ≤ m) (hhi : m ≤ 139) (hc : m % 8 = 7) :
    ∀ t ∈ ({m, 4 * m, 16 * m} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) := by
  interval_cases m
  · exact exists_120 hc
  · exact exists_121 hc
  · exact exists_122 hc
  · exact exists_123 hc
  · exact exists_124 hc
  · exact exists_125 hc
  · exact exists_126 hc
  · exact exists_127 hc
  · exact exists_128 hc
  · exact exists_129 hc
  · exact exists_130 hc
  · exact exists_131 hc
  · exact exists_132 hc
  · exact exists_133 hc
  · exact exists_134 hc
  · exact exists_135 hc
  · exact exists_136 hc
  · exact exists_137 hc
  · exact exists_138 hc
  · exact exists_139 hc
private theorem exists_block_140_150 (m : ℕ) (hlo : 140 ≤ m) (hhi : m ≤ 150) (hc : m % 8 = 7) :
    ∀ t ∈ ({m, 4 * m, 16 * m} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) := by
  interval_cases m
  · exact exists_140 hc
  · exact exists_141 hc
  · exact exists_142 hc
  · exact exists_143 hc
  · exact exists_144 hc
  · exact exists_145 hc
  · exact exists_146 hc
  · exact exists_147 hc
  · exact exists_148 hc
  · exact exists_149 hc
  · exact exists_150 hc

private theorem exists_of_range (m : ℕ) (hlo : 0 ≤ m) (hN : m ≤ 150) (hc : m % 8 = 7) :
    ∀ t ∈ ({m, 4 * m, 16 * m} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) := by
  rcases Nat.lt_or_ge m 20 with h20 | h20
  · exact exists_block_0_19 m hlo (Nat.lt_succ_iff.mp h20) hc
  rcases Nat.lt_or_ge m 40 with h40 | h40
  · exact exists_block_20_39 m h20 (Nat.lt_succ_iff.mp h40) hc
  rcases Nat.lt_or_ge m 60 with h60 | h60
  · exact exists_block_40_59 m h40 (Nat.lt_succ_iff.mp h60) hc
  rcases Nat.lt_or_ge m 80 with h80 | h80
  · exact exists_block_60_79 m h60 (Nat.lt_succ_iff.mp h80) hc
  rcases Nat.lt_or_ge m 100 with h100 | h100
  · exact exists_block_80_99 m h80 (Nat.lt_succ_iff.mp h100) hc
  rcases Nat.lt_or_ge m 120 with h120 | h120
  · exact exists_block_100_119 m h100 (Nat.lt_succ_iff.mp h120) hc
  rcases Nat.lt_or_ge m 140 with h140 | h140
  · exact exists_block_120_139 m h120 (Nat.lt_succ_iff.mp h140) hc
  exact exists_block_140_150 m h140 hN hc

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 150 → m % 8 = 7 → ∀ t ∈ ({m, 4 * m, 16 * m} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w)

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m % 8 = 7 → ∀ t ∈ ({m, 4 * m, 16 * m} : Finset ℕ), ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w)

theorem H1_holds : H1 := by
  intro m hN hc
  exact exists_of_range m (Nat.zero_le m) hN hc

theorem main : H1 → H2 → OMA.R_oeis_a301375_R1.H2 := by
  intro h1 h2 m hc
  rcases Nat.lt_or_ge 150 m with h | h
  · exact h2 m h hc
  · exact h1 m h hc

end OMA.R_oeis_a301375_R1_H2_R1
