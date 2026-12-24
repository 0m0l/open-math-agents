import OMAReductions.R_oeis_a275471_R1_H1_R1_H2_R1
import Mathlib

/-
  For b ≤ 150, b is a sum of two squares or 128b + 97 = z^2 + 32(u^2 + v^2), contradicting a hypothesis of H2 of oeis-a275471.R1.H1.R1.H2.R1.
  The leftover is the same statement for b > 150.
-/

namespace OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a275471

private theorem exists_0 (hs : ¬ (∃ u v : ℕ, 0 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 0 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 0 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 0, by decide⟩ hs
private theorem exists_1 (hs : ¬ (∃ u v : ℕ, 1 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 1 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 1 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 1, by decide⟩ hs
private theorem exists_2 (hs : ¬ (∃ u v : ℕ, 2 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 2 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 2 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 1, by decide⟩ hs
private theorem exists_3 (hs : ¬ (∃ u v : ℕ, 3 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 3 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 3 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 2, 15, by decide⟩ hb
private theorem exists_4 (hs : ¬ (∃ u v : ℕ, 4 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 4 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 4 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 2, by decide⟩ hs
private theorem exists_5 (hs : ¬ (∃ u v : ℕ, 5 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 5 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 5 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 2, by decide⟩ hs
private theorem exists_6 (hs : ¬ (∃ u v : ℕ, 6 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 6 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 6 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 4, 15, by decide⟩ hb
private theorem exists_7 (hs : ¬ (∃ u v : ℕ, 7 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 7 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 7 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 1, 31, by decide⟩ hb
private theorem exists_8 (hs : ¬ (∃ u v : ℕ, 8 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 8 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 8 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 2, by decide⟩ hs
private theorem exists_9 (hs : ¬ (∃ u v : ℕ, 9 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 9 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 9 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 3, by decide⟩ hs
private theorem exists_10 (hs : ¬ (∃ u v : ℕ, 10 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 10 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 10 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 3, by decide⟩ hs
private theorem exists_11 (hs : ¬ (∃ u v : ℕ, 11 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 11 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 11 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 6, 15, by decide⟩ hb
private theorem exists_12 (hs : ¬ (∃ u v : ℕ, 12 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 12 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 12 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 4, 33, by decide⟩ hb
private theorem exists_13 (hs : ¬ (∃ u v : ℕ, 13 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 13 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 13 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 3, by decide⟩ hs
private theorem exists_14 (hs : ¬ (∃ u v : ℕ, 14 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 14 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 14 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 6, 15, by decide⟩ hb
private theorem exists_15 (hs : ¬ (∃ u v : ℕ, 15 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 15 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 15 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 5, 33, by decide⟩ hb
private theorem exists_16 (hs : ¬ (∃ u v : ℕ, 16 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 16 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 16 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 4, by decide⟩ hs
private theorem exists_17 (hs : ¬ (∃ u v : ℕ, 17 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 17 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 17 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 4, by decide⟩ hs
private theorem exists_18 (hs : ¬ (∃ u v : ℕ, 18 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 18 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 18 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 3, by decide⟩ hs
private theorem exists_19 (hs : ¬ (∃ u v : ℕ, 19 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 19 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 19 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 6, 15, by decide⟩ hb
private theorem exists_20 (hs : ¬ (∃ u v : ℕ, 20 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 20 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 20 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 4, by decide⟩ hs
private theorem exists_21 (hs : ¬ (∃ u v : ℕ, 21 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 21 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 21 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 8, 15, by decide⟩ hb
private theorem exists_22 (hs : ¬ (∃ u v : ℕ, 22 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 22 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 22 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 9, 17, by decide⟩ hb
private theorem exists_23 (hs : ¬ (∃ u v : ℕ, 23 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 23 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 23 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 8, 31, by decide⟩ hb
private theorem exists_24 (hs : ¬ (∃ u v : ℕ, 24 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 24 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 24 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 9, 17, by decide⟩ hb
private theorem exists_25 (hs : ¬ (∃ u v : ℕ, 25 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 25 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 25 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 5, by decide⟩ hs
private theorem exists_26 (hs : ¬ (∃ u v : ℕ, 26 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 26 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 26 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 5, by decide⟩ hs
private theorem exists_27 (hs : ¬ (∃ u v : ℕ, 27 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 27 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 27 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 10, 15, by decide⟩ hb
private theorem exists_28 (hs : ¬ (∃ u v : ℕ, 28 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 28 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 28 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 9, 17, by decide⟩ hb
private theorem exists_29 (hs : ¬ (∃ u v : ℕ, 29 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 29 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 29 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 5, by decide⟩ hs
private theorem exists_30 (hs : ¬ (∃ u v : ℕ, 30 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 30 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 30 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 10, 15, by decide⟩ hb
private theorem exists_31 (hs : ¬ (∃ u v : ℕ, 31 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 31 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 31 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 9, 31, by decide⟩ hb
private theorem exists_32 (hs : ¬ (∃ u v : ℕ, 32 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 32 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 32 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 4, by decide⟩ hs
private theorem exists_33 (hs : ¬ (∃ u v : ℕ, 33 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 33 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 33 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 8, 15, by decide⟩ hb
private theorem exists_34 (hs : ¬ (∃ u v : ℕ, 34 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 34 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 34 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 5, by decide⟩ hs
private theorem exists_35 (hs : ¬ (∃ u v : ℕ, 35 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 35 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 35 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 10, 15, by decide⟩ hb
private theorem exists_36 (hs : ¬ (∃ u v : ℕ, 36 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 36 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 36 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 6, by decide⟩ hs
private theorem exists_37 (hs : ¬ (∃ u v : ℕ, 37 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 37 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 37 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 6, by decide⟩ hs
private theorem exists_38 (hs : ¬ (∃ u v : ℕ, 38 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 38 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 38 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 12, 15, by decide⟩ hb
private theorem exists_39 (hs : ¬ (∃ u v : ℕ, 39 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 39 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 39 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 11, 33, by decide⟩ hb
private theorem exists_40 (hs : ¬ (∃ u v : ℕ, 40 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 40 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 40 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 6, by decide⟩ hs
private theorem exists_41 (hs : ¬ (∃ u v : ℕ, 41 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 41 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 41 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 5, by decide⟩ hs
private theorem exists_42 (hs : ¬ (∃ u v : ℕ, 42 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 42 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 42 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 10, 15, by decide⟩ hb
private theorem exists_43 (hs : ¬ (∃ u v : ℕ, 43 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 43 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 43 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 12, 31, by decide⟩ hb
private theorem exists_44 (hs : ¬ (∃ u v : ℕ, 44 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 44 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 44 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 13, 17, by decide⟩ hb
private theorem exists_45 (hs : ¬ (∃ u v : ℕ, 45 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 45 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 45 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 6, by decide⟩ hs
private theorem exists_46 (hs : ¬ (∃ u v : ℕ, 46 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 46 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 46 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 12, 15, by decide⟩ hb
private theorem exists_47 (hs : ¬ (∃ u v : ℕ, 47 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 47 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 47 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 11, 33, by decide⟩ hb
private theorem exists_48 (hs : ¬ (∃ u v : ℕ, 48 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 48 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 48 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 0, 79, by decide⟩ hb
private theorem exists_49 (hs : ¬ (∃ u v : ℕ, 49 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 49 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 49 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 7, by decide⟩ hs
private theorem exists_50 (hs : ¬ (∃ u v : ℕ, 50 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 50 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 50 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 7, by decide⟩ hs
private theorem exists_51 (hs : ¬ (∃ u v : ℕ, 51 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 51 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 51 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 14, 15, by decide⟩ hb
private theorem exists_52 (hs : ¬ (∃ u v : ℕ, 52 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 52 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 52 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 6, by decide⟩ hs
private theorem exists_53 (hs : ¬ (∃ u v : ℕ, 53 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 53 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 53 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 7, by decide⟩ hs
private theorem exists_54 (hs : ¬ (∃ u v : ℕ, 54 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 54 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 54 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 14, 15, by decide⟩ hb
private theorem exists_55 (hs : ¬ (∃ u v : ℕ, 55 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 55 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 55 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 12, 31, by decide⟩ hb
private theorem exists_56 (hs : ¬ (∃ u v : ℕ, 56 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 56 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 56 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 13, 17, by decide⟩ hb
private theorem exists_57 (hs : ¬ (∃ u v : ℕ, 57 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 57 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 57 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 14, 33, by decide⟩ hb
private theorem exists_58 (hs : ¬ (∃ u v : ℕ, 58 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 58 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 58 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 7, by decide⟩ hs
private theorem exists_59 (hs : ¬ (∃ u v : ℕ, 59 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 59 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 59 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 14, 15, by decide⟩ hb
private theorem exists_60 (hs : ¬ (∃ u v : ℕ, 60 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 60 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 60 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 15, 17, by decide⟩ hb
private theorem exists_61 (hs : ¬ (∃ u v : ℕ, 61 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 61 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 61 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 6, by decide⟩ hs
private theorem exists_62 (hs : ¬ (∃ u v : ℕ, 62 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 62 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 62 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 12, 15, by decide⟩ hb
private theorem exists_63 (hs : ¬ (∃ u v : ℕ, 63 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 63 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 63 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 15, 31, by decide⟩ hb
private theorem exists_64 (hs : ¬ (∃ u v : ℕ, 64 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 64 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 64 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 8, by decide⟩ hs
private theorem exists_65 (hs : ¬ (∃ u v : ℕ, 65 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 65 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 65 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 8, by decide⟩ hs
private theorem exists_66 (hs : ¬ (∃ u v : ℕ, 66 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 66 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 66 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 16, 15, by decide⟩ hb
private theorem exists_67 (hs : ¬ (∃ u v : ℕ, 67 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 67 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 67 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 15, 31, by decide⟩ hb
private theorem exists_68 (hs : ¬ (∃ u v : ℕ, 68 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 68 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 68 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 8, by decide⟩ hs
private theorem exists_69 (hs : ¬ (∃ u v : ℕ, 69 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 69 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 69 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 16, 15, by decide⟩ hb
private theorem exists_70 (hs : ¬ (∃ u v : ℕ, 70 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 70 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 70 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 15, 17, by decide⟩ hb
private theorem exists_71 (hs : ¬ (∃ u v : ℕ, 71 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 71 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 71 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 16, 31, by decide⟩ hb
private theorem exists_72 (hs : ¬ (∃ u v : ℕ, 72 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 72 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 72 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 6, by decide⟩ hs
private theorem exists_73 (hs : ¬ (∃ u v : ℕ, 73 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 73 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 73 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 8, by decide⟩ hs
private theorem exists_74 (hs : ¬ (∃ u v : ℕ, 74 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 74 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 74 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 7, by decide⟩ hs
private theorem exists_75 (hs : ¬ (∃ u v : ℕ, 75 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 75 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 75 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 14, 15, by decide⟩ hb
private theorem exists_76 (hs : ¬ (∃ u v : ℕ, 76 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 76 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 76 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 17, 17, by decide⟩ hb
private theorem exists_77 (hs : ¬ (∃ u v : ℕ, 77 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 77 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 77 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 16, 31, by decide⟩ hb
private theorem exists_78 (hs : ¬ (∃ u v : ℕ, 78 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 78 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 78 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 15, 17, by decide⟩ hb
private theorem exists_79 (hs : ¬ (∃ u v : ℕ, 79 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 79 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 79 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 17, 31, by decide⟩ hb
private theorem exists_80 (hs : ¬ (∃ u v : ℕ, 80 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 80 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 80 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 8, by decide⟩ hs
private theorem exists_81 (hs : ¬ (∃ u v : ℕ, 81 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 81 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 81 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 9, by decide⟩ hs
private theorem exists_82 (hs : ¬ (∃ u v : ℕ, 82 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 82 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 82 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 9, by decide⟩ hs
private theorem exists_83 (hs : ¬ (∃ u v : ℕ, 83 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 83 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 83 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 18, 15, by decide⟩ hb
private theorem exists_84 (hs : ¬ (∃ u v : ℕ, 84 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 84 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 84 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 17, 33, by decide⟩ hb
private theorem exists_85 (hs : ¬ (∃ u v : ℕ, 85 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 85 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 85 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 9, by decide⟩ hs
private theorem exists_86 (hs : ¬ (∃ u v : ℕ, 86 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 86 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 86 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 18, 15, by decide⟩ hb
private theorem exists_87 (hs : ¬ (∃ u v : ℕ, 87 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 87 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 87 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 14, 33, by decide⟩ hb
private theorem exists_88 (hs : ¬ (∃ u v : ℕ, 88 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 88 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 88 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 15, 17, by decide⟩ hb
private theorem exists_89 (hs : ¬ (∃ u v : ℕ, 89 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 89 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 89 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 8, by decide⟩ hs
private theorem exists_90 (hs : ¬ (∃ u v : ℕ, 90 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 90 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 90 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 9, by decide⟩ hs
private theorem exists_91 (hs : ¬ (∃ u v : ℕ, 91 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 91 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 91 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 18, 15, by decide⟩ hb
private theorem exists_92 (hs : ¬ (∃ u v : ℕ, 92 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 92 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 92 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 19, 17, by decide⟩ hb
private theorem exists_93 (hs : ¬ (∃ u v : ℕ, 93 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 93 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 93 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 15, 47, by decide⟩ hb
private theorem exists_94 (hs : ¬ (∃ u v : ℕ, 94 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 94 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 94 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 19, 17, by decide⟩ hb
private theorem exists_95 (hs : ¬ (∃ u v : ℕ, 95 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 95 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 95 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 17, 31, by decide⟩ hb
private theorem exists_96 (hs : ¬ (∃ u v : ℕ, 96 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 96 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 96 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 17, 33, by decide⟩ hb
private theorem exists_97 (hs : ¬ (∃ u v : ℕ, 97 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 97 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 97 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 9, by decide⟩ hs
private theorem exists_98 (hs : ¬ (∃ u v : ℕ, 98 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 98 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 98 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 7, by decide⟩ hs
private theorem exists_99 (hs : ¬ (∃ u v : ℕ, 99 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 99 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 99 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 14, 15, by decide⟩ hb
private theorem exists_100 (hs : ¬ (∃ u v : ℕ, 100 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 100 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 100 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 10, by decide⟩ hs
private theorem exists_101 (hs : ¬ (∃ u v : ℕ, 101 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 101 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 101 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 10, by decide⟩ hs
private theorem exists_102 (hs : ¬ (∃ u v : ℕ, 102 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 102 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 102 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 20, 15, by decide⟩ hb
private theorem exists_103 (hs : ¬ (∃ u v : ℕ, 103 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 103 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 103 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 15, 47, by decide⟩ hb
private theorem exists_104 (hs : ¬ (∃ u v : ℕ, 104 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 104 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 104 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 10, by decide⟩ hs
private theorem exists_105 (hs : ¬ (∃ u v : ℕ, 105 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 105 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 105 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 20, 15, by decide⟩ hb
private theorem exists_106 (hs : ¬ (∃ u v : ℕ, 106 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 106 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 106 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 9, by decide⟩ hs
private theorem exists_107 (hs : ¬ (∃ u v : ℕ, 107 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 107 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 107 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 18, 15, by decide⟩ hb
private theorem exists_108 (hs : ¬ (∃ u v : ℕ, 108 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 108 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 108 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 18, 31, by decide⟩ hb
private theorem exists_109 (hs : ¬ (∃ u v : ℕ, 109 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 109 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 109 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 10, by decide⟩ hs
private theorem exists_110 (hs : ¬ (∃ u v : ℕ, 110 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 110 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 110 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 20, 15, by decide⟩ hb
private theorem exists_111 (hs : ¬ (∃ u v : ℕ, 111 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 111 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 111 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 11, 81, by decide⟩ hb
private theorem exists_112 (hs : ¬ (∃ u v : ℕ, 112 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 112 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 112 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 21, 17, by decide⟩ hb
private theorem exists_113 (hs : ¬ (∃ u v : ℕ, 113 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 113 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 113 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 8, by decide⟩ hs
private theorem exists_114 (hs : ¬ (∃ u v : ℕ, 114 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 114 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 114 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 16, 15, by decide⟩ hb
private theorem exists_115 (hs : ¬ (∃ u v : ℕ, 115 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 115 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 115 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 17, 31, by decide⟩ hb
private theorem exists_116 (hs : ¬ (∃ u v : ℕ, 116 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 116 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 116 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 10, by decide⟩ hs
private theorem exists_117 (hs : ¬ (∃ u v : ℕ, 117 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 117 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 117 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 9, by decide⟩ hs
private theorem exists_118 (hs : ¬ (∃ u v : ℕ, 118 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 118 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 118 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 18, 15, by decide⟩ hb
private theorem exists_119 (hs : ¬ (∃ u v : ℕ, 119 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 119 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 119 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 20, 31, by decide⟩ hb
private theorem exists_120 (hs : ¬ (∃ u v : ℕ, 120 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 120 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 120 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 20, 33, by decide⟩ hb
private theorem exists_121 (hs : ¬ (∃ u v : ℕ, 121 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 121 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 121 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 11, by decide⟩ hs
private theorem exists_122 (hs : ¬ (∃ u v : ℕ, 122 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 122 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 122 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 11, by decide⟩ hs
private theorem exists_123 (hs : ¬ (∃ u v : ℕ, 123 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 123 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 123 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 22, 15, by decide⟩ hb
private theorem exists_124 (hs : ¬ (∃ u v : ℕ, 124 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 124 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 124 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 21, 17, by decide⟩ hb
private theorem exists_125 (hs : ¬ (∃ u v : ℕ, 125 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 125 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 125 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 11, by decide⟩ hs
private theorem exists_126 (hs : ¬ (∃ u v : ℕ, 126 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 126 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 126 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 22, 15, by decide⟩ hb
private theorem exists_127 (hs : ¬ (∃ u v : ℕ, 127 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 127 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 127 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 20, 31, by decide⟩ hb
private theorem exists_128 (hs : ¬ (∃ u v : ℕ, 128 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 128 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 128 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 8, by decide⟩ hs
private theorem exists_129 (hs : ¬ (∃ u v : ℕ, 129 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 129 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 129 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 16, 15, by decide⟩ hb
private theorem exists_130 (hs : ¬ (∃ u v : ℕ, 130 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 130 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 130 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 11, by decide⟩ hs
private theorem exists_131 (hs : ¬ (∃ u v : ℕ, 131 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 131 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 131 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 22, 15, by decide⟩ hb
private theorem exists_132 (hs : ¬ (∃ u v : ℕ, 132 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 132 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 132 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 21, 17, by decide⟩ hb
private theorem exists_133 (hs : ¬ (∃ u v : ℕ, 133 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 133 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 133 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 21, 31, by decide⟩ hb
private theorem exists_134 (hs : ¬ (∃ u v : ℕ, 134 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 134 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 134 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 23, 17, by decide⟩ hb
private theorem exists_135 (hs : ¬ (∃ u v : ℕ, 135 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 135 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 135 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 22, 33, by decide⟩ hb
private theorem exists_136 (hs : ¬ (∃ u v : ℕ, 136 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 136 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 136 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 10, by decide⟩ hs
private theorem exists_137 (hs : ¬ (∃ u v : ℕ, 137 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 137 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 137 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 11, by decide⟩ hs
private theorem exists_138 (hs : ¬ (∃ u v : ℕ, 138 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 138 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 138 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 22, 15, by decide⟩ hb
private theorem exists_139 (hs : ¬ (∃ u v : ℕ, 139 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 139 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 139 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 23, 31, by decide⟩ hb
private theorem exists_140 (hs : ¬ (∃ u v : ℕ, 140 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 140 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 140 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 23, 17, by decide⟩ hb
private theorem exists_141 (hs : ¬ (∃ u v : ℕ, 141 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 141 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 141 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 23, 33, by decide⟩ hb
private theorem exists_142 (hs : ¬ (∃ u v : ℕ, 142 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 142 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 142 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 21, 17, by decide⟩ hb
private theorem exists_143 (hs : ¬ (∃ u v : ℕ, 143 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 143 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 143 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 23, 31, by decide⟩ hb
private theorem exists_144 (hs : ¬ (∃ u v : ℕ, 144 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 144 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 144 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 12, by decide⟩ hs
private theorem exists_145 (hs : ¬ (∃ u v : ℕ, 145 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 145 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 145 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 12, by decide⟩ hs
private theorem exists_146 (hs : ¬ (∃ u v : ℕ, 146 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 146 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 146 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 11, by decide⟩ hs
private theorem exists_147 (hs : ¬ (∃ u v : ℕ, 147 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 147 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 147 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 22, 15, by decide⟩ hb
private theorem exists_148 (hs : ¬ (∃ u v : ℕ, 148 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 148 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 148 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 12, by decide⟩ hs
private theorem exists_149 (hs : ¬ (∃ u v : ℕ, 149 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 149 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 149 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 10, by decide⟩ hs
private theorem exists_150 (hs : ¬ (∃ u v : ℕ, 150 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 150 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) : ∃ t u v z : ℕ, 128 * 150 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 20, 15, by decide⟩ hb
private theorem exists_block_0_19 (b : ℕ) (hlo : 0 ≤ b) (hhi : b ≤ 19) (hs : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_0 hs hb
  · exact exists_1 hs hb
  · exact exists_2 hs hb
  · exact exists_3 hs hb
  · exact exists_4 hs hb
  · exact exists_5 hs hb
  · exact exists_6 hs hb
  · exact exists_7 hs hb
  · exact exists_8 hs hb
  · exact exists_9 hs hb
  · exact exists_10 hs hb
  · exact exists_11 hs hb
  · exact exists_12 hs hb
  · exact exists_13 hs hb
  · exact exists_14 hs hb
  · exact exists_15 hs hb
  · exact exists_16 hs hb
  · exact exists_17 hs hb
  · exact exists_18 hs hb
  · exact exists_19 hs hb
private theorem exists_block_20_39 (b : ℕ) (hlo : 20 ≤ b) (hhi : b ≤ 39) (hs : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_20 hs hb
  · exact exists_21 hs hb
  · exact exists_22 hs hb
  · exact exists_23 hs hb
  · exact exists_24 hs hb
  · exact exists_25 hs hb
  · exact exists_26 hs hb
  · exact exists_27 hs hb
  · exact exists_28 hs hb
  · exact exists_29 hs hb
  · exact exists_30 hs hb
  · exact exists_31 hs hb
  · exact exists_32 hs hb
  · exact exists_33 hs hb
  · exact exists_34 hs hb
  · exact exists_35 hs hb
  · exact exists_36 hs hb
  · exact exists_37 hs hb
  · exact exists_38 hs hb
  · exact exists_39 hs hb
private theorem exists_block_40_59 (b : ℕ) (hlo : 40 ≤ b) (hhi : b ≤ 59) (hs : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_40 hs hb
  · exact exists_41 hs hb
  · exact exists_42 hs hb
  · exact exists_43 hs hb
  · exact exists_44 hs hb
  · exact exists_45 hs hb
  · exact exists_46 hs hb
  · exact exists_47 hs hb
  · exact exists_48 hs hb
  · exact exists_49 hs hb
  · exact exists_50 hs hb
  · exact exists_51 hs hb
  · exact exists_52 hs hb
  · exact exists_53 hs hb
  · exact exists_54 hs hb
  · exact exists_55 hs hb
  · exact exists_56 hs hb
  · exact exists_57 hs hb
  · exact exists_58 hs hb
  · exact exists_59 hs hb
private theorem exists_block_60_79 (b : ℕ) (hlo : 60 ≤ b) (hhi : b ≤ 79) (hs : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_60 hs hb
  · exact exists_61 hs hb
  · exact exists_62 hs hb
  · exact exists_63 hs hb
  · exact exists_64 hs hb
  · exact exists_65 hs hb
  · exact exists_66 hs hb
  · exact exists_67 hs hb
  · exact exists_68 hs hb
  · exact exists_69 hs hb
  · exact exists_70 hs hb
  · exact exists_71 hs hb
  · exact exists_72 hs hb
  · exact exists_73 hs hb
  · exact exists_74 hs hb
  · exact exists_75 hs hb
  · exact exists_76 hs hb
  · exact exists_77 hs hb
  · exact exists_78 hs hb
  · exact exists_79 hs hb
private theorem exists_block_80_99 (b : ℕ) (hlo : 80 ≤ b) (hhi : b ≤ 99) (hs : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_80 hs hb
  · exact exists_81 hs hb
  · exact exists_82 hs hb
  · exact exists_83 hs hb
  · exact exists_84 hs hb
  · exact exists_85 hs hb
  · exact exists_86 hs hb
  · exact exists_87 hs hb
  · exact exists_88 hs hb
  · exact exists_89 hs hb
  · exact exists_90 hs hb
  · exact exists_91 hs hb
  · exact exists_92 hs hb
  · exact exists_93 hs hb
  · exact exists_94 hs hb
  · exact exists_95 hs hb
  · exact exists_96 hs hb
  · exact exists_97 hs hb
  · exact exists_98 hs hb
  · exact exists_99 hs hb
private theorem exists_block_100_119 (b : ℕ) (hlo : 100 ≤ b) (hhi : b ≤ 119) (hs : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_100 hs hb
  · exact exists_101 hs hb
  · exact exists_102 hs hb
  · exact exists_103 hs hb
  · exact exists_104 hs hb
  · exact exists_105 hs hb
  · exact exists_106 hs hb
  · exact exists_107 hs hb
  · exact exists_108 hs hb
  · exact exists_109 hs hb
  · exact exists_110 hs hb
  · exact exists_111 hs hb
  · exact exists_112 hs hb
  · exact exists_113 hs hb
  · exact exists_114 hs hb
  · exact exists_115 hs hb
  · exact exists_116 hs hb
  · exact exists_117 hs hb
  · exact exists_118 hs hb
  · exact exists_119 hs hb
private theorem exists_block_120_139 (b : ℕ) (hlo : 120 ≤ b) (hhi : b ≤ 139) (hs : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_120 hs hb
  · exact exists_121 hs hb
  · exact exists_122 hs hb
  · exact exists_123 hs hb
  · exact exists_124 hs hb
  · exact exists_125 hs hb
  · exact exists_126 hs hb
  · exact exists_127 hs hb
  · exact exists_128 hs hb
  · exact exists_129 hs hb
  · exact exists_130 hs hb
  · exact exists_131 hs hb
  · exact exists_132 hs hb
  · exact exists_133 hs hb
  · exact exists_134 hs hb
  · exact exists_135 hs hb
  · exact exists_136 hs hb
  · exact exists_137 hs hb
  · exact exists_138 hs hb
  · exact exists_139 hs hb
private theorem exists_block_140_150 (b : ℕ) (hlo : 140 ≤ b) (hhi : b ≤ 150) (hs : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_140 hs hb
  · exact exists_141 hs hb
  · exact exists_142 hs hb
  · exact exists_143 hs hb
  · exact exists_144 hs hb
  · exact exists_145 hs hb
  · exact exists_146 hs hb
  · exact exists_147 hs hb
  · exact exists_148 hs hb
  · exact exists_149 hs hb
  · exact exists_150 hs hb

private theorem exists_of_range (b : ℕ) (hlo : 0 ≤ b) (hN : b ≤ 150) (hs : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  rcases Nat.lt_or_ge b 20 with h20 | h20
  · exact exists_block_0_19 b hlo (Nat.lt_succ_iff.mp h20) hs hb
  rcases Nat.lt_or_ge b 40 with h40 | h40
  · exact exists_block_20_39 b h20 (Nat.lt_succ_iff.mp h40) hs hb
  rcases Nat.lt_or_ge b 60 with h60 | h60
  · exact exists_block_40_59 b h40 (Nat.lt_succ_iff.mp h60) hs hb
  rcases Nat.lt_or_ge b 80 with h80 | h80
  · exact exists_block_60_79 b h60 (Nat.lt_succ_iff.mp h80) hs hb
  rcases Nat.lt_or_ge b 100 with h100 | h100
  · exact exists_block_80_99 b h80 (Nat.lt_succ_iff.mp h100) hs hb
  rcases Nat.lt_or_ge b 120 with h120 | h120
  · exact exists_block_100_119 b h100 (Nat.lt_succ_iff.mp h120) hs hb
  rcases Nat.lt_or_ge b 140 with h140 | h140
  · exact exists_block_120_139 b h120 (Nat.lt_succ_iff.mp h140) hs hb
  exact exists_block_140_150 b h140 hN hs hb

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 150 → ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2) → ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2)) → ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2))

def H2 : Prop :=
  ∀ b : ℕ, 150 < b → ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2) → ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2)) → ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2))

theorem H1_holds : H1 := by
  intro b hN hs hb
  exact exists_of_range b (Nat.zero_le b) hN hs hb

theorem main : H1 → H2 → OMA.R_oeis_a275471_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 b hs hb
  rcases Nat.lt_or_ge 150 b with h | h
  · exact h2 b h hs hb
  · exact h1 b h hs hb

end OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1
