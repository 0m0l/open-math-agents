import OMAReductions.R_oeis_a352259_R1_H2_R1
import Mathlib

/-
  Explicit witnesses for n ≤ 150 of H2 of oeis-a352259.R1.H2.R1; excluded values and slice values are contradictory.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_oeis_a352259_R1_H2_R1_H2_R1

private theorem exists_0 (he : 0 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (0 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 0 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 0 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 0 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 0 :=
  ⟨0, 0, 0, 0, by decide, by decide⟩
private theorem exists_1 (he : 1 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (1 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 1 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 1 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 1 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 1 :=
  ⟨0, 1, 0, 0, by decide, by decide⟩
private theorem exists_2 (he : 2 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (2 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 2 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 2 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 2 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 2 :=
  ⟨0, 0, 1, 0, by decide, by decide⟩
private theorem exists_3 (he : 3 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (3 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 3 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 3 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 3 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 3 :=
  ⟨0, 0, 0, 1, by decide, by decide⟩
private theorem exists_4 (he : 4 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (4 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 4 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 4 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 4 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 4 :=
  ⟨0, 1, 0, 1, by decide, by decide⟩
private theorem exists_5 (he : 5 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (5 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 5 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 5 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 5 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 5 :=
  ⟨0, 0, 1, 1, by decide, by decide⟩
private theorem exists_6 (he : 6 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (6 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 6 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 6 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 6 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 6 :=
  ⟨0, 2, 1, 0, by decide, by decide⟩
private theorem exists_7 (he : 7 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (7 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 7 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 7 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 7 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 7 :=
  ⟨0, 1, 1, 1, by decide, by decide⟩
private theorem exists_8 (he : 8 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (8 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 8 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 8 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 8 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 8 :=
  ⟨0, 0, 2, 0, by decide, by decide⟩
private theorem exists_9 (he : 9 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (9 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 9 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 9 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 9 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 9 :=
  ⟨0, 1, 2, 0, by decide, by decide⟩
private theorem exists_10 (he : 10 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (10 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 10 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 10 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 10 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 10 :=
  ⟨1, 1, 2, 0, by decide, by decide⟩
private theorem exists_11 (he : 11 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (11 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 11 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 11 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 11 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 11 :=
  ⟨0, 0, 2, 1, by decide, by decide⟩
private theorem exists_12 (he : 12 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (12 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 12 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 12 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 12 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 12 :=
  absurd ⟨0, 0, 0, by decide, Or.inl (by decide)⟩ hs
private theorem exists_13 (he : 13 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (13 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 13 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 13 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 13 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 13 :=
  absurd ⟨0, 0, 1, by decide, Or.inl (by decide)⟩ hs
private theorem exists_14 (he : 14 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (14 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 14 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 14 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 14 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 14 :=
  absurd ⟨0, 1, 1, by decide, Or.inl (by decide)⟩ hs
private theorem exists_15 (he : 15 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (15 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 15 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 15 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 15 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 15 :=
  absurd ⟨1, 1, 1, by decide, Or.inl (by decide)⟩ hs
private theorem exists_16 (he : 16 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (16 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 16 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 16 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 16 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 16 :=
  absurd ⟨0, 0, 2, by decide, Or.inl (by decide)⟩ hs
private theorem exists_17 (he : 17 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (17 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 17 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 17 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 17 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 17 :=
  absurd ⟨0, 1, 2, by decide, Or.inl (by decide)⟩ hs
private theorem exists_18 (he : 18 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (18 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 18 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 18 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 18 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 18 :=
  absurd ⟨1, 1, 2, by decide, Or.inl (by decide)⟩ hs
private theorem exists_19 (he : 19 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (19 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 19 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 19 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 19 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 19 :=
  ⟨0, 1, 3, 0, by decide, by decide⟩
private theorem exists_20 (he : 20 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (20 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 20 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 20 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 20 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 20 :=
  absurd ⟨0, 2, 2, by decide, Or.inl (by decide)⟩ hs
private theorem exists_21 (he : 21 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (21 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 21 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 21 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 21 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 21 :=
  absurd ⟨0, 0, 3, by decide, Or.inl (by decide)⟩ hs
private theorem exists_22 (he : 22 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (22 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 22 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 22 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 22 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 22 :=
  absurd ⟨0, 1, 3, by decide, Or.inl (by decide)⟩ hs
private theorem exists_23 (he : 23 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (23 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 23 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 23 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 23 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 23 :=
  absurd ⟨1, 1, 3, by decide, Or.inl (by decide)⟩ hs
private theorem exists_24 (he : 24 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (24 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 24 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 24 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 24 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 24 :=
  ⟨0, 4, 2, 0, by decide, by decide⟩
private theorem exists_25 (he : 25 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (25 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 25 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 25 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 25 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 25 :=
  absurd ⟨0, 2, 3, by decide, Or.inl (by decide)⟩ hs
private theorem exists_26 (he : 26 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (26 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 26 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 26 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 26 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 26 :=
  absurd ⟨1, 2, 3, by decide, Or.inl (by decide)⟩ hs
private theorem exists_27 (he : 27 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (27 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 27 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 27 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 27 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 27 :=
  absurd ⟨0, 1, 2, by decide, Or.inr (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩))⟩ hs
private theorem exists_28 (he : 28 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (28 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 28 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 28 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 28 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 28 :=
  absurd ⟨0, 0, 4, by decide, Or.inl (by decide)⟩ hs
private theorem exists_29 (he : 29 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (29 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 29 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 29 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 29 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 29 :=
  absurd ⟨0, 1, 4, by decide, Or.inl (by decide)⟩ hs
private theorem exists_30 (he : 30 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (30 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 30 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 30 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 30 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 30 :=
  absurd ⟨0, 3, 3, by decide, Or.inl (by decide)⟩ hs
private theorem exists_31 (he : 31 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (31 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 31 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 31 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 31 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 31 :=
  absurd ⟨0, 2, 2, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_32 (he : 32 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (32 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 32 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 32 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 32 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 32 :=
  absurd ⟨0, 2, 4, by decide, Or.inl (by decide)⟩ hs
private theorem exists_33 (he : 33 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (33 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 33 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 33 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 33 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 33 :=
  absurd ⟨0, 2, 3, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_34 (he : 34 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (34 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 34 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 34 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 34 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 34 :=
  absurd ⟨1, 2, 3, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_35 (he : 35 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (35 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 35 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 35 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 35 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 35 :=
  absurd ⟨0, 2, 4, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_36 (he : 36 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (36 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 36 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 36 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 36 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 36 :=
  absurd ⟨0, 3, 3, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_37 (he : 37 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (37 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 37 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 37 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 37 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 37 :=
  absurd ⟨0, 0, 5, by decide, Or.inl (by decide)⟩ hs
private theorem exists_38 (he : 38 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (38 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 38 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 38 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 38 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 38 :=
  absurd ⟨0, 1, 5, by decide, Or.inl (by decide)⟩ hs
private theorem exists_39 (he : 39 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (39 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 39 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 39 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 39 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 39 :=
  absurd ⟨0, 3, 4, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_40 (he : 40 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (40 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 40 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 40 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 40 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40 :=
  absurd ⟨0, 2, 4, by decide, Or.inr (Or.inr (Or.inr ⟨by decide, by decide, by decide, by decide⟩))⟩ hs
private theorem exists_41 (he : 41 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (41 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 41 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 41 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 41 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41 :=
  absurd ⟨0, 2, 5, by decide, Or.inl (by decide)⟩ hs
private theorem exists_42 (he : 42 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (42 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 42 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 42 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 42 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 42 :=
  absurd ⟨0, 3, 5, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_43 (he : 43 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (43 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 43 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 43 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 43 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 43 :=
  absurd ⟨0, 4, 4, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_44 (he : 44 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (44 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 44 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 44 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 44 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 44 :=
  absurd ⟨0, 4, 4, by decide, Or.inl (by decide)⟩ hs
private theorem exists_45 (he : 45 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (45 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 45 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 45 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 45 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 45 :=
  absurd ⟨0, 3, 6, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_46 (he : 46 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (46 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 46 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 46 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 46 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 46 :=
  absurd ⟨0, 3, 5, by decide, Or.inl (by decide)⟩ hs
private theorem exists_47 (he : 47 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (47 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 47 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 47 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 47 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 47 :=
  absurd ⟨0, 4, 5, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_48 (he : 48 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (48 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 48 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 48 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 48 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 48 :=
  absurd ⟨0, 0, 6, by decide, Or.inl (by decide)⟩ hs
private theorem exists_49 (he : 49 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (49 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 49 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 49 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 49 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 49 :=
  absurd ⟨0, 1, 6, by decide, Or.inl (by decide)⟩ hs
private theorem exists_50 (he : 50 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (50 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 50 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 50 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 50 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 50 :=
  absurd ⟨1, 1, 6, by decide, Or.inl (by decide)⟩ hs
private theorem exists_51 (he : 51 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (51 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 51 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 51 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 51 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 51 :=
  absurd ⟨0, 4, 6, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_52 (he : 52 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (52 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 52 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 52 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 52 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 52 :=
  absurd ⟨0, 2, 6, by decide, Or.inl (by decide)⟩ hs
private theorem exists_53 (he : 53 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (53 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 53 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 53 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 53 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 53 :=
  absurd ⟨0, 4, 5, by decide, Or.inl (by decide)⟩ hs
private theorem exists_54 (he : 54 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (54 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 54 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 54 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 54 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 54 :=
  absurd ⟨1, 4, 5, by decide, Or.inl (by decide)⟩ hs
private theorem exists_55 (he : 55 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (55 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 55 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 55 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 55 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 55 :=
  absurd ⟨0, 4, 7, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_56 (he : 56 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (56 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 56 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 56 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 56 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 56 :=
  absurd ⟨0, 4, 6, by decide, Or.inr (Or.inr (Or.inr ⟨by decide, by decide, by decide, by decide⟩))⟩ hs
private theorem exists_57 (he : 57 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (57 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 57 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 57 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 57 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 57 :=
  absurd ⟨0, 3, 6, by decide, Or.inl (by decide)⟩ hs
private theorem exists_58 (he : 58 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (58 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 58 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 58 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 58 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 58 :=
  absurd ⟨1, 3, 6, by decide, Or.inl (by decide)⟩ hs
private theorem exists_59 (he : 59 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (59 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 59 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 59 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 59 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 59 :=
  absurd ⟨0, 4, 8, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_60 (he : 60 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (60 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 60 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 60 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 60 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 60 :=
  absurd ⟨1, 4, 8, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_61 (he : 61 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (61 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 61 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 61 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 61 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 61 :=
  absurd ⟨0, 0, 7, by decide, Or.inl (by decide)⟩ hs
private theorem exists_62 (he : 62 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (62 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 62 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 62 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 62 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 62 :=
  absurd ⟨0, 1, 7, by decide, Or.inl (by decide)⟩ hs
private theorem exists_63 (he : 63 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (63 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 63 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 63 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 63 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 63 :=
  absurd ⟨0, 6, 6, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_64 (he : 64 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (64 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 64 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 64 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 64 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 64 :=
  absurd ⟨0, 4, 6, by decide, Or.inl (by decide)⟩ hs
private theorem exists_65 (he : 65 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (65 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 65 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 65 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 65 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 65 :=
  absurd ⟨0, 2, 7, by decide, Or.inl (by decide)⟩ hs
private theorem exists_66 (he : 66 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (66 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 66 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 66 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 66 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 66 :=
  absurd ⟨1, 2, 7, by decide, Or.inl (by decide)⟩ hs
private theorem exists_67 (he : 67 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (67 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 67 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 67 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 67 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 67 :=
  absurd ⟨0, 5, 8, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_68 (he : 68 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (68 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 68 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 68 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 68 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 68 :=
  absurd ⟨0, 6, 6, by decide, Or.inr (Or.inr (Or.inr ⟨by decide, by decide, by decide, by decide⟩))⟩ hs
private theorem exists_69 (he : 69 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (69 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 69 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 69 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 69 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 69 :=
  absurd ⟨0, 6, 7, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_70 (he : 70 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (70 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 70 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 70 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 70 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 70 :=
  absurd ⟨0, 3, 7, by decide, Or.inl (by decide)⟩ hs
private theorem exists_71 (he : 71 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (71 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 71 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 71 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 71 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 71 :=
  absurd ⟨1, 3, 7, by decide, Or.inl (by decide)⟩ hs
private theorem exists_72 (he : 72 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (72 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 72 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 72 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 72 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 72 :=
  absurd ⟨0, 5, 9, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_73 (he : 73 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (73 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 73 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 73 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 73 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 73 :=
  absurd ⟨0, 5, 6, by decide, Or.inl (by decide)⟩ hs
private theorem exists_74 (he : 74 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (74 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 74 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 74 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 74 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 74 :=
  absurd ⟨1, 5, 6, by decide, Or.inl (by decide)⟩ hs
private theorem exists_75 (he : 75 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (75 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 75 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 75 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 75 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 75 :=
  absurd ⟨0, 6, 8, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_76 (he : 76 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (76 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 76 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 76 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 76 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 76 :=
  absurd ⟨0, 0, 8, by decide, Or.inl (by decide)⟩ hs
private theorem exists_77 (he : 77 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (77 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 77 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 77 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 77 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 77 :=
  absurd ⟨0, 1, 8, by decide, Or.inl (by decide)⟩ hs
private theorem exists_78 (he : 78 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (78 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 78 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 78 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 78 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 78 :=
  absurd ⟨1, 1, 8, by decide, Or.inl (by decide)⟩ hs
private theorem exists_79 (he : 79 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (79 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 79 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 79 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 79 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 79 :=
  ⟨0, 1, 3, 4, by decide, by decide⟩
private theorem exists_80 (he : 80 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (80 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 80 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 80 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 80 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 80 :=
  absurd ⟨0, 2, 8, by decide, Or.inl (by decide)⟩ hs
private theorem exists_81 (he : 81 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (81 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 81 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 81 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 81 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 81 :=
  absurd ⟨0, 6, 9, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_82 (he : 82 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (82 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 82 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 82 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 82 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 82 :=
  absurd ⟨1, 6, 9, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_83 (he : 83 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (83 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 83 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 83 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 83 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 83 :=
  absurd ⟨0, 7, 8, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_84 (he : 84 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (84 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 84 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 84 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 84 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 84 :=
  absurd ⟨0, 6, 6, by decide, Or.inl (by decide)⟩ hs
private theorem exists_85 (he : 85 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (85 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 85 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 85 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 85 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 85 :=
  absurd ⟨0, 3, 8, by decide, Or.inl (by decide)⟩ hs
private theorem exists_86 (he : 86 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (86 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 86 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 86 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 86 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 86 :=
  absurd ⟨0, 5, 7, by decide, Or.inl (by decide)⟩ hs
private theorem exists_87 (he : 87 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (87 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 87 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 87 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 87 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 87 :=
  absurd ⟨0, 6, 10, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_88 (he : 88 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (88 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 88 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 88 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 88 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 88 :=
  absurd ⟨1, 6, 10, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_89 (he : 89 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (89 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 89 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 89 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 89 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 89 :=
  ⟨0, 3, 2, 4, by decide, by decide⟩
private theorem exists_90 (he : 90 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (90 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 90 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 90 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 90 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 90 :=
  absurd ⟨0, 7, 9, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_91 (he : 91 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (91 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 91 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 91 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 91 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 91 :=
  absurd ⟨0, 8, 8, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_92 (he : 92 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (92 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 92 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 92 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 92 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 92 :=
  absurd ⟨0, 4, 8, by decide, Or.inl (by decide)⟩ hs
private theorem exists_93 (he : 93 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (93 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 93 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 93 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 93 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 93 :=
  absurd ⟨0, 0, 9, by decide, Or.inl (by decide)⟩ hs
private theorem exists_94 (he : 94 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (94 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 94 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 94 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 94 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 94 :=
  absurd ⟨0, 1, 9, by decide, Or.inl (by decide)⟩ hs
private theorem exists_95 (he : 95 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (95 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 95 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 95 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 95 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 95 :=
  absurd ⟨0, 5, 14, by decide, Or.inr (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩))⟩ hs
private theorem exists_96 (he : 96 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (96 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 96 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 96 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 96 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 96 :=
  absurd ⟨0, 8, 8, by decide, Or.inr (Or.inr (Or.inr ⟨by decide, by decide, by decide, by decide⟩))⟩ hs
private theorem exists_97 (he : 97 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (97 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 97 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 97 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 97 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 97 :=
  absurd ⟨0, 2, 9, by decide, Or.inl (by decide)⟩ hs
private theorem exists_98 (he : 98 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (98 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 98 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 98 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 98 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 98 :=
  absurd ⟨1, 2, 9, by decide, Or.inl (by decide)⟩ hs
private theorem exists_99 (he : 99 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (99 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 99 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 99 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 99 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 99 :=
  absurd ⟨0, 6, 12, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_100 (he : 100 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (100 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 100 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 100 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 100 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 100 :=
  absurd ⟨0, 5, 15, by decide, Or.inr (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩))⟩ hs
private theorem exists_101 (he : 101 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (101 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 101 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 101 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 101 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 101 :=
  absurd ⟨0, 5, 8, by decide, Or.inl (by decide)⟩ hs
private theorem exists_102 (he : 102 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (102 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 102 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 102 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 102 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 102 :=
  absurd ⟨0, 3, 9, by decide, Or.inl (by decide)⟩ hs
private theorem exists_103 (he : 103 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (103 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 103 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 103 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 103 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 103 :=
  absurd ⟨0, 6, 13, by decide, Or.inr (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩))⟩ hs
private theorem exists_104 (he : 104 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (104 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 104 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 104 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 104 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 104 :=
  absurd ⟨0, 7, 11, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_105 (he : 105 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (105 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 105 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 105 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 105 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 105 :=
  absurd ⟨1, 7, 11, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_106 (he : 106 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (106 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 106 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 106 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 106 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 106 :=
  absurd (by decide) he
private theorem exists_107 (he : 107 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (107 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 107 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 107 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 107 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 107 :=
  absurd ⟨0, 8, 10, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_108 (he : 108 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (108 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 108 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 108 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 108 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 108 :=
  absurd ⟨0, 9, 9, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_109 (he : 109 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (109 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 109 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 109 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 109 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 109 :=
  absurd ⟨0, 4, 9, by decide, Or.inl (by decide)⟩ hs
private theorem exists_110 (he : 110 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (110 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 110 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 110 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 110 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 110 :=
  absurd ⟨0, 7, 7, by decide, Or.inl (by decide)⟩ hs
private theorem exists_111 (he : 111 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (111 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 111 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 111 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 111 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 111 :=
  absurd ⟨0, 7, 12, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_112 (he : 112 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (112 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 112 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 112 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 112 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 112 :=
  absurd ⟨0, 0, 10, by decide, Or.inl (by decide)⟩ hs
private theorem exists_113 (he : 113 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (113 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 113 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 113 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 113 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 113 :=
  absurd ⟨0, 1, 10, by decide, Or.inl (by decide)⟩ hs
private theorem exists_114 (he : 114 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (114 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 114 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 114 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 114 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 114 :=
  absurd ⟨1, 1, 10, by decide, Or.inl (by decide)⟩ hs
private theorem exists_115 (he : 115 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (115 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 115 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 115 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 115 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 115 :=
  absurd ⟨0, 8, 11, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_116 (he : 116 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (116 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 116 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 116 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 116 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 116 :=
  absurd ⟨0, 2, 10, by decide, Or.inl (by decide)⟩ hs
private theorem exists_117 (he : 117 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (117 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 117 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 117 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 117 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 117 :=
  absurd ⟨0, 9, 10, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_118 (he : 118 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (118 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 118 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 118 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 118 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 118 :=
  absurd ⟨0, 5, 9, by decide, Or.inl (by decide)⟩ hs
private theorem exists_119 (he : 119 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (119 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 119 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 119 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 119 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 119 :=
  absurd ⟨1, 5, 9, by decide, Or.inl (by decide)⟩ hs
private theorem exists_120 (he : 120 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (120 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 120 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 120 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 120 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 120 :=
  ⟨0, 0, 6, 4, by decide, by decide⟩
private theorem exists_121 (he : 121 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (121 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 121 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 121 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 121 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 121 :=
  absurd ⟨0, 3, 10, by decide, Or.inl (by decide)⟩ hs
private theorem exists_122 (he : 122 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (122 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 122 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 122 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 122 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 122 :=
  absurd ⟨1, 3, 10, by decide, Or.inl (by decide)⟩ hs
private theorem exists_123 (he : 123 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (123 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 123 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 123 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 123 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 123 :=
  absurd ⟨0, 8, 12, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_124 (he : 124 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (124 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 124 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 124 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 124 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 124 :=
  absurd ⟨1, 8, 12, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_125 (he : 125 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (125 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 125 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 125 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 125 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 125 :=
  absurd ⟨0, 7, 8, by decide, Or.inl (by decide)⟩ hs
private theorem exists_126 (he : 126 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (126 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 126 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 126 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 126 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 126 :=
  absurd ⟨0, 9, 11, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_127 (he : 127 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (127 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 127 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 127 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 127 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 127 :=
  absurd ⟨0, 10, 10, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_128 (he : 128 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (128 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 128 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 128 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 128 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 128 :=
  absurd ⟨0, 4, 10, by decide, Or.inl (by decide)⟩ hs
private theorem exists_129 (he : 129 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (129 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 129 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 129 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 129 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 129 :=
  absurd ⟨0, 6, 9, by decide, Or.inl (by decide)⟩ hs
private theorem exists_130 (he : 130 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (130 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 130 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 130 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 130 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 130 :=
  absurd ⟨0, 7, 15, by decide, Or.inr (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩))⟩ hs
private theorem exists_131 (he : 131 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (131 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 131 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 131 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 131 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 131 :=
  absurd ⟨0, 8, 13, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_132 (he : 132 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (132 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 132 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 132 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 132 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 132 :=
  absurd ⟨0, 10, 10, by decide, Or.inr (Or.inr (Or.inr ⟨by decide, by decide, by decide, by decide⟩))⟩ hs
private theorem exists_133 (he : 133 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (133 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 133 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 133 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 133 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 133 :=
  absurd ⟨0, 0, 11, by decide, Or.inl (by decide)⟩ hs
private theorem exists_134 (he : 134 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (134 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 134 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 134 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 134 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 134 :=
  absurd ⟨0, 1, 11, by decide, Or.inl (by decide)⟩ hs
private theorem exists_135 (he : 135 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (135 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 135 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 135 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 135 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 135 :=
  absurd ⟨0, 9, 12, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_136 (he : 136 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (136 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 136 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 136 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 136 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 136 :=
  absurd ⟨1, 9, 12, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_137 (he : 137 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (137 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 137 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 137 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 137 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 137 :=
  absurd ⟨0, 2, 11, by decide, Or.inl (by decide)⟩ hs
private theorem exists_138 (he : 138 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (138 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 138 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 138 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 138 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 138 :=
  absurd ⟨1, 2, 11, by decide, Or.inl (by decide)⟩ hs
private theorem exists_139 (he : 139 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (139 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 139 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 139 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 139 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 139 :=
  absurd ⟨0, 8, 14, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_140 (he : 140 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (140 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 140 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 140 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 140 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 140 :=
  absurd ⟨0, 8, 8, by decide, Or.inl (by decide)⟩ hs
private theorem exists_141 (he : 141 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (141 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 141 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 141 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 141 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 141 :=
  absurd ⟨1, 8, 8, by decide, Or.inl (by decide)⟩ hs
private theorem exists_142 (he : 142 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (142 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 142 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 142 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 142 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 142 :=
  absurd ⟨0, 3, 11, by decide, Or.inl (by decide)⟩ hs
private theorem exists_143 (he : 143 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (143 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 143 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 143 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 143 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 143 :=
  absurd ⟨1, 3, 11, by decide, Or.inl (by decide)⟩ hs
private theorem exists_144 (he : 144 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (144 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 144 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 144 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 144 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 144 :=
  absurd ⟨0, 9, 13, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_145 (he : 145 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (145 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 145 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 145 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 145 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 145 :=
  absurd ⟨1, 9, 13, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_146 (he : 146 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (146 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 146 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 146 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 146 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 146 :=
  ⟨0, 0, 7, 4, by decide, by decide⟩
private theorem exists_147 (he : 147 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (147 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 147 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 147 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 147 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 147 :=
  absurd ⟨0, 8, 15, by decide, Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩ hs
private theorem exists_148 (he : 148 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (148 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 148 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 148 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 148 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 148 :=
  absurd ⟨0, 6, 10, by decide, Or.inl (by decide)⟩ hs
private theorem exists_149 (he : 149 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (149 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 149 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 149 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 149 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 149 :=
  absurd ⟨0, 4, 11, by decide, Or.inl (by decide)⟩ hs
private theorem exists_150 (he : 150 ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (150 = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ 150 = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ 150 = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ 150 = w + 32 + a*b)))) : ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 150 :=
  absurd ⟨1, 4, 11, by decide, Or.inl (by decide)⟩ hs
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (he : n ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (n = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ n = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ n = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ n = w + 32 + a*b)))) :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n := by
  interval_cases n
  · exact exists_0 he hs
  · exact exists_1 he hs
  · exact exists_2 he hs
  · exact exists_3 he hs
  · exact exists_4 he hs
  · exact exists_5 he hs
  · exact exists_6 he hs
  · exact exists_7 he hs
  · exact exists_8 he hs
  · exact exists_9 he hs
  · exact exists_10 he hs
  · exact exists_11 he hs
  · exact exists_12 he hs
  · exact exists_13 he hs
  · exact exists_14 he hs
  · exact exists_15 he hs
  · exact exists_16 he hs
  · exact exists_17 he hs
  · exact exists_18 he hs
  · exact exists_19 he hs
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (he : n ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (n = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ n = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ n = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ n = w + 32 + a*b)))) :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n := by
  interval_cases n
  · exact exists_20 he hs
  · exact exists_21 he hs
  · exact exists_22 he hs
  · exact exists_23 he hs
  · exact exists_24 he hs
  · exact exists_25 he hs
  · exact exists_26 he hs
  · exact exists_27 he hs
  · exact exists_28 he hs
  · exact exists_29 he hs
  · exact exists_30 he hs
  · exact exists_31 he hs
  · exact exists_32 he hs
  · exact exists_33 he hs
  · exact exists_34 he hs
  · exact exists_35 he hs
  · exact exists_36 he hs
  · exact exists_37 he hs
  · exact exists_38 he hs
  · exact exists_39 he hs
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (he : n ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (n = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ n = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ n = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ n = w + 32 + a*b)))) :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n := by
  interval_cases n
  · exact exists_40 he hs
  · exact exists_41 he hs
  · exact exists_42 he hs
  · exact exists_43 he hs
  · exact exists_44 he hs
  · exact exists_45 he hs
  · exact exists_46 he hs
  · exact exists_47 he hs
  · exact exists_48 he hs
  · exact exists_49 he hs
  · exact exists_50 he hs
  · exact exists_51 he hs
  · exact exists_52 he hs
  · exact exists_53 he hs
  · exact exists_54 he hs
  · exact exists_55 he hs
  · exact exists_56 he hs
  · exact exists_57 he hs
  · exact exists_58 he hs
  · exact exists_59 he hs
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (he : n ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (n = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ n = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ n = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ n = w + 32 + a*b)))) :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n := by
  interval_cases n
  · exact exists_60 he hs
  · exact exists_61 he hs
  · exact exists_62 he hs
  · exact exists_63 he hs
  · exact exists_64 he hs
  · exact exists_65 he hs
  · exact exists_66 he hs
  · exact exists_67 he hs
  · exact exists_68 he hs
  · exact exists_69 he hs
  · exact exists_70 he hs
  · exact exists_71 he hs
  · exact exists_72 he hs
  · exact exists_73 he hs
  · exact exists_74 he hs
  · exact exists_75 he hs
  · exact exists_76 he hs
  · exact exists_77 he hs
  · exact exists_78 he hs
  · exact exists_79 he hs
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (he : n ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (n = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ n = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ n = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ n = w + 32 + a*b)))) :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n := by
  interval_cases n
  · exact exists_80 he hs
  · exact exists_81 he hs
  · exact exists_82 he hs
  · exact exists_83 he hs
  · exact exists_84 he hs
  · exact exists_85 he hs
  · exact exists_86 he hs
  · exact exists_87 he hs
  · exact exists_88 he hs
  · exact exists_89 he hs
  · exact exists_90 he hs
  · exact exists_91 he hs
  · exact exists_92 he hs
  · exact exists_93 he hs
  · exact exists_94 he hs
  · exact exists_95 he hs
  · exact exists_96 he hs
  · exact exists_97 he hs
  · exact exists_98 he hs
  · exact exists_99 he hs
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (he : n ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (n = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ n = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ n = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ n = w + 32 + a*b)))) :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n := by
  interval_cases n
  · exact exists_100 he hs
  · exact exists_101 he hs
  · exact exists_102 he hs
  · exact exists_103 he hs
  · exact exists_104 he hs
  · exact exists_105 he hs
  · exact exists_106 he hs
  · exact exists_107 he hs
  · exact exists_108 he hs
  · exact exists_109 he hs
  · exact exists_110 he hs
  · exact exists_111 he hs
  · exact exists_112 he hs
  · exact exists_113 he hs
  · exact exists_114 he hs
  · exact exists_115 he hs
  · exact exists_116 he hs
  · exact exists_117 he hs
  · exact exists_118 he hs
  · exact exists_119 he hs
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (he : n ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (n = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ n = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ n = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ n = w + 32 + a*b)))) :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n := by
  interval_cases n
  · exact exists_120 he hs
  · exact exists_121 he hs
  · exact exists_122 he hs
  · exact exists_123 he hs
  · exact exists_124 he hs
  · exact exists_125 he hs
  · exact exists_126 he hs
  · exact exists_127 he hs
  · exact exists_128 he hs
  · exact exists_129 he hs
  · exact exists_130 he hs
  · exact exists_131 he hs
  · exact exists_132 he hs
  · exact exists_133 he hs
  · exact exists_134 he hs
  · exact exists_135 he hs
  · exact exists_136 he hs
  · exact exists_137 he hs
  · exact exists_138 he hs
  · exact exists_139 he hs
private theorem exists_block_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) (he : n ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (n = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ n = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ n = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ n = w + 32 + a*b)))) :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n := by
  interval_cases n
  · exact exists_140 he hs
  · exact exists_141 he hs
  · exact exists_142 he hs
  · exact exists_143 he hs
  · exact exists_144 he hs
  · exact exists_145 he hs
  · exact exists_146 he hs
  · exact exists_147 he hs
  · exact exists_148 he hs
  · exact exists_149 he hs
  · exact exists_150 he hs

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) (he : n ∉ ({106, 744, 5469, 331269} : Finset ℕ)) (hs : ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (n = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ n = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ n = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ n = w + 32 + a*b)))) :
    ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) he hs
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) he hs
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) he hs
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) he hs
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) he hs
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) he hs
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) he hs
  exact exists_block_140_150 n h140 hN he hs

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → n ∉ ({106, 744, 5469, 331269} : Finset ℕ) → ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (n = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ n = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ n = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ n = w + 32 + a*b))) → ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ∉ ({106, 744, 5469, 331269} : Finset ℕ) → ¬ (∃ w a b : ℕ, w ≤ 1 ∧ (n = w + 12 + a^2 + b^2 ∨ (a ≤ b ∧ b ≤ 2*a ∧ n = w + 27 + a*b) ∨ (2*a ≤ b ∧ b ≤ 3*a ∧ n = w + 25 + a*b) ∨ (a ≤ b ∧ b ≤ 3*a ∧ a % 2 = b % 2 ∧ n = w + 32 + a*b))) → ∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n

theorem H1_holds : H1 := by
  intro n hN he hs
  exact exists_of_range n (Nat.zero_le n) hN he hs

theorem main : H1 → H2 → OMA.R_oeis_a352259_R1_H2_R1.H2 := by
  intro h1 h2 n he hs
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h he hs
  · exact h1 n h he hs

end OMA.R_oeis_a352259_R1_H2_R1_H2_R1
